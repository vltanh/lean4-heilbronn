module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmmmpmppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmmpmppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((90971/250000),(150143/250000)), ((146199/1000000),(75171/250000)), ((519899/1000000),(42149/62500)), ((9839/12500),(907/1000)), ((95869/250000),(42149/62500)), ((170799/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((586141/1000000),(188801/250000)), ((305793/1000000),(475733/1000000)), ((113169/500000),(449437/1000000)), ((116911/250000),(129383/200000)), ((929903/1000000),(1)), ((12857/31250),(136563/250000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (1,3,8) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (1,8,9) false, Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(27779237579/62500000000)⟩, ⟨areaIndex (2,5,9),false,(191024217137/250000000000)⟩, ⟨areaIndex (2,5,7),false,(482638110967/1000000000000)⟩,
   ⟨areaIndex (2,4,9),false,(138655584149/250000000000)⟩, ⟨areaIndex (2,3,9),false,(29740816647/125000000000)⟩, ⟨areaIndex (2,3,5),false,(951649393/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(233415624037/250000000000)⟩, ⟨areaIndex (1,4,5),false,(42149/62500)⟩, ⟨areaIndex (1,3,9),false,(52890410547/125000000000)⟩,
   ⟨areaIndex (1,3,5),false,(986403493/1000000000)⟩, ⟨areaIndex (0,5,9),false,(159029/250000)⟩, ⟨areaIndex (0,3,9),false,(61947/125000)⟩,
   ⟨areaIndex (0,2,9),false,(7154138579/12500000000)⟩, ⟨areaIndex (0,2,5),false,(6702913321/15625000000)⟩, ⟨areaIndex (0,2,4),false,(42149/62500)⟩,
   ⟨areaIndex (0,2,3),false,(12612845943/15625000000)⟩, ⟨areaIndex (0,1,9),false,(7407880879/12500000000)⟩, ⟨areaIndex (0,1,5),false,(11954368959/62500000000)⟩,
   ⟨areaIndex (0,1,4),false,(1312794391/2500000000)⟩, ⟨areaIndex (0,1,3),false,(43294374797/62500000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(10875091753/62500000000)⟩, ⟨areaIndex (3,8,9),true,(13777337439/125000000000)⟩,
   ⟨areaIndex (3,5,9),true,(60217/250000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(3397254909/25000000000)⟩,
   ⟨areaIndex (3,4,7),true,(9594047617/62500000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(95869/250000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(69994600371/250000000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(80889557/100000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,9),true,(1062711569/2500000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(333554703/400000000)⟩, ⟨areaIndex (1,3,4),true,(3603701/10000000)⟩,
   ⟨areaIndex (1,2,8),true,(5125728973/50000000000)⟩, ⟨areaIndex (1,2,5),true,(7488340557/40000000000)⟩, ⟨areaIndex (1,2,4),true,(43843/200000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(98064927951/250000000000)⟩, ⟨areaIndex (0,4,5),true,(24295409587/250000000000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(253423/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(3012154057/15625000000)⟩, ⟨areaIndex (0,2,9),true,(22693301357/62500000000)⟩, ⟨areaIndex (0,2,5),true,(131754364277/1000000000000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(979101487/5000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(106440169991/250000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (27779237579/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (191024217137/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (482638110967/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (138655584149/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (29740816647/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (951649393/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (233415624037/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (42149/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (52890410547/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (986403493/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (159029/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (61947/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (7154138579/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (6702913321/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (42149/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (12612845943/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (7407880879/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (11954368959/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (1312794391/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (43294374797/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (10875091753/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,8,9) true true
      [((-1),[10, 13]), ((1),[3, 10]), ((1),[13]), ((1),[11, 12]), ((-1),[11]), ((-1),[3, 12])] (13777337439/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (60217/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,8) true true
      [((-1),[4, 11]), ((1),[3, 4]), ((1),[11]), ((1),[10]), ((-1),[]), ((-1),[3, 10])] (3397254909/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (9594047617/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (95869/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (69994600371/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (80889557/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (1062711569/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (333554703/400000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (3603701/10000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true true
      [((-1),[2, 11]), ((1),[1, 11])] (5125728973/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (7488340557/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (43843/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (98064927951/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true true
      [((-1),[4, 5]), ((1),[0, 4])] (24295409587/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (253423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (3012154057/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (22693301357/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (131754364277/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (979101487/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (106440169991/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,1,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,9) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,3,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (2,3,4) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,1,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,2,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨1,3,5,7,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨2,0,3,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨8,0,2,5,7⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨8,2,5,7,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 0 2 1 3 4 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 3 1 2 4 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 0 3 2 4 5 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 0 9 1 5 7 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 0 9 2 3 4 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 0 9 2 5 7 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 1 4 0 3 8 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 1 5 0 3 8 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 4 8 0 1 2 3

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 5 8 0 2 3 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 7 8 2 3 5 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,1,3,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,3,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,3,8,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,5,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (1,2,3,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,4,5,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,7,8,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (2,3,4,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,5,7,8)

def clause37 : Clause := [(relation37.index facts false).getD []]

def terms38 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms39 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .fan (0,3,7) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (0,4,9) 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (0,5,9) 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (1,2,3) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (1,3,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (1,5,7) 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (1,8,9) 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (2,4,5) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (2,5,7) 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (2,8,9) 7

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨8,0,1,3,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨9,0,1,3,7⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨9,2,5,7,8⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 0 8 2 3 4 5

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 0 8 2 3 5 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 0 9 1 2 4 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 0 9 2 3 5 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 1 4 0 3 7 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 1 8 3 4 5 9

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 2 3 0 5 7 8

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 2 5 0 1 7 9

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 2 5 1 3 4 8

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 7 9 1 3 4 8

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 8 9 2 3 4 5

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (0,2,3,5)

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (0,3,5,7)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (0,4,8,9)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (1,3,7,9)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .fan (1,4,5) 8

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨5,0,1,4,9⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨8,0,2,3,9⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 0 9 2 3 7 8

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 2 5 1 3 7 8

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 4 8 1 2 3 5

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .affine (0,2,3,8)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (0,2,5,8)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (2,3,5,7)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .affine (2,4,5,8)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .fan (0,2,3) 8

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .plucker ⟨8,0,2,3,7⟩

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨8,3,5,7,9⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .six 8 9 2 3 4 7

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .six 8 9 2 3 5 7

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .affine (2,3,8,9)

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .fan (2,3,5) 8

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .plucker ⟨8,0,3,7,9⟩

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .plucker ⟨8,2,3,7,9⟩

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .plucker ⟨9,0,3,5,8⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[15, 54],⟨areaIndex (2,7,8),false,(207373/1000000)⟩⟩, .regular ⟨.polynomial 1,[65, 54, 41],⟨areaIndex (0,1,9),true,(19091/50000)⟩⟩,
   .regular ⟨.polynomial 2,[14, 55, 32],⟨areaIndex (0,2,7),false,(96583/250000)⟩⟩, .regular ⟨.polynomial 3,[60, 55, 26],⟨areaIndex (0,3,9),true,(148109/500000)⟩⟩,
   .regular ⟨.polynomial 3,[15, 61, 56],⟨areaIndex (3,8,9),false,(38697/125000)⟩⟩, .regular ⟨.polynomial 4,[43, 39, 32],⟨areaIndex (2,3,4),true,(21219/62500)⟩⟩,
   .regular ⟨.polynomial 5,[72, 58, 4, 63, 17],⟨areaIndex (0,1,8),true,(3031/20000)⟩⟩, .regular ⟨.polynomial 6,[70, 59, 68, 64, 18],⟨areaIndex (0,2,8),true,(99187/500000)⟩⟩,
   .regular ⟨.polynomial 7,[68, 60, 65, 63, 19],⟨areaIndex (0,4,8),true,(27447/250000)⟩⟩, .regular ⟨.polynomial 8,[55, 49, 54, 50, 17],⟨areaIndex (1,5,7),true,(16791/50000)⟩⟩,
   .regular ⟨.polynomial 9,[73, 43, 72, 48, 15],⟨areaIndex (0,2,7),true,(216339/1000000)⟩⟩, .regular ⟨.polynomial 10,[74, 42, 24, 15, 16],⟨areaIndex (0,2,9),true,(398853/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(398853/1000000)⟩, ⟨areaIndex (0,2,7),true,(216339/1000000)⟩, ⟨areaIndex (1,5,7),true,(16791/50000)⟩,
   ⟨areaIndex (0,4,8),true,(27447/250000)⟩, ⟨areaIndex (0,2,8),true,(99187/500000)⟩, ⟨areaIndex (0,1,8),true,(3031/20000)⟩,
   ⟨areaIndex (2,3,4),true,(21219/62500)⟩, ⟨areaIndex (3,8,9),false,(38697/125000)⟩, ⟨areaIndex (0,3,9),true,(148109/500000)⟩,
   ⟨areaIndex (0,2,7),false,(96583/250000)⟩, ⟨areaIndex (0,1,9),true,(19091/50000)⟩, ⟨areaIndex (2,7,8),false,(207373/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[63, 45, 61, 50, 17],⟨areaIndex (1,2,7),true,(10009/100000)⟩⟩, .regular ⟨.polynomial 12,[51, 44, 49, 46, 18],⟨areaIndex (2,7,9),true,(47543/500000)⟩⟩,
   .regular ⟨.polynomial 13,[73, 51, 71, 53, 29],⟨areaIndex (3,5,8),true,(18109/100000)⟩⟩, .regular ⟨.polynomial 14,[64, 0, 61, 47, 20],⟨areaIndex (1,5,8),true,(23423/200000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 37, 70, 48, 15],⟨areaIndex (0,5,8),true,(130671/1000000)⟩⟩, .regular ⟨.polynomial 16,[49, 37, 46, 38, 16],⟨areaIndex (5,8,9),true,(166829/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[73, 58, 71, 60, 34],⟨areaIndex (4,7,9),true,(128263/1000000)⟩⟩, .regular ⟨.polynomial 18,[66, 11, 45, 86, 62, 82, 33],⟨areaIndex (1,3,8),true,(220449/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[70, 77, 63, 83, 68, 80, 39],⟨areaIndex (2,4,8),true,(151133/1000000)⟩⟩, .regular ⟨.polynomial 20,[56, 78, 53, 81, 0, 80, 36],⟨areaIndex (4,5,8),true,(113837/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[12, 74, 43, 20, 6, 75, 32],⟨areaIndex (1,7,8),true,(3051/25000)⟩⟩, .regular ⟨.polynomial 22,[17, 76, 57, 19, 61, 78, 35],⟨areaIndex (3,4,7),true,(522/3125)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(522/3125)⟩, ⟨areaIndex (1,7,8),true,(3051/25000)⟩, ⟨areaIndex (4,5,8),true,(113837/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(151133/1000000)⟩, ⟨areaIndex (1,3,8),true,(220449/1000000)⟩, ⟨areaIndex (4,7,9),true,(128263/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(166829/1000000)⟩, ⟨areaIndex (0,5,8),true,(130671/1000000)⟩, ⟨areaIndex (1,5,8),true,(23423/200000)⟩,
   ⟨areaIndex (3,5,8),true,(18109/100000)⟩, ⟨areaIndex (2,7,9),true,(47543/500000)⟩, ⟨areaIndex (1,2,7),true,(10009/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[57, 76, 45, 12, 56, 77, 34],⟨areaIndex (2,7,8),true,(56349/500000)⟩⟩, .regular ⟨.polynomial 24,[82, 67, 77, 72, 21, 68, 43],⟨areaIndex (3,8,9),true,(191567/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[83, 67, 78, 72, 21, 43, 37],⟨areaIndex (1,5,8),true,(167241/1000000)⟩⟩, .regular ⟨.polynomial 26,[94, 53, 78, 18, 90, 70, 46],⟨areaIndex (2,4,8),true,(38909/250000)⟩⟩,
   .regular ⟨.polynomial 27,[91, 49, 66, 11, 86, 60, 25],⟨areaIndex (3,5,8),true,(265681/1000000)⟩⟩, .regular ⟨.polynomial 28,[68, 49, 53, 4, 65, 50, 30],⟨areaIndex (3,7,8),true,(145297/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[23, 87, 10],⟨areaIndex (0,1,3),true,(464999/1000000)⟩⟩, .regular ⟨.polynomial 30,[88, 85, 1],⟨areaIndex (0,3,7),true,(331297/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[89, 84, 6],⟨areaIndex (0,3,9),true,(377567/1000000)⟩⟩, .regular ⟨.polynomial 32,[16, 87, 54],⟨areaIndex (0,5,7),true,(316671/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 79, 72],⟨areaIndex (1,2,3),true,(28609/100000)⟩⟩, .regular ⟨.polynomial 34,[78, 8, 13],⟨areaIndex (1,4,5),true,(187039/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(187039/500000)⟩, ⟨areaIndex (1,2,3),true,(28609/100000)⟩, ⟨areaIndex (0,5,7),true,(316671/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(377567/1000000)⟩, ⟨areaIndex (0,3,7),true,(331297/1000000)⟩, ⟨areaIndex (0,1,3),true,(464999/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(145297/1000000)⟩, ⟨areaIndex (3,5,8),true,(265681/1000000)⟩, ⟨areaIndex (2,4,8),true,(38909/250000)⟩,
   ⟨areaIndex (1,5,8),true,(167241/1000000)⟩, ⟨areaIndex (3,8,9),true,(191567/1000000)⟩, ⟨areaIndex (2,7,8),true,(56349/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[13, 76, 56],⟨areaIndex (1,8,9),true,(7701/25000)⟩⟩, .regular ⟨.polynomial 36,[75, 71, 13],⟨areaIndex (2,3,4),true,(4413/12500)⟩⟩,
   .regular ⟨.polynomial 37,[70, 13, 59],⟨areaIndex (2,5,7),true,(149349/500000)⟩⟩, .support 38 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [5, 41] ⟨areaIndex (0,2,5),true,(167269/1000000)⟩,
   .regular ⟨.polynomial 39,[5],⟨areaIndex (1,2,5),true,(28609/100000)⟩⟩, .regular ⟨.polynomial 40,[69],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 41,[4],⟨areaIndex (2,4,5),false,(8087/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[62, 23, 100, 36, 99, 7, 71],⟨areaIndex (4,5,8),true,(66033/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[62, 87, 35, 37, 107, 9, 6],⟨areaIndex (2,3,8),true,(188827/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[63, 88, 36, 38, 13, 90, 21],⟨areaIndex (3,7,8),true,(156571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,0,2, true⟩,[62, 86, 99, 110, 113, 58],⟨areaIndex (0,2,7),false,(94527/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,0,5, false⟩,[63, 87, 100, 111, 64, 57],⟨areaIndex (0,5,7),false,(116621/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(116621/250000)⟩, ⟨areaIndex (0,2,7),false,(94527/250000)⟩, ⟨areaIndex (3,7,8),true,(156571/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(188827/500000)⟩, ⟨areaIndex (4,5,8),true,(66033/500000)⟩, ⟨areaIndex (2,4,5),false,(8087/12500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(28609/100000)⟩, ⟨areaIndex (0,2,5),true,(167269/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(149349/500000)⟩, ⟨areaIndex (2,3,4),true,(4413/12500)⟩, ⟨areaIndex (1,8,9),true,(7701/25000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,9, true⟩,[64, 88, 101, 112, 15, 92],⟨areaIndex (3,7,9),true,(103033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[64, 87, 17, 38, 9, 7],⟨areaIndex (2,5,7),false,(410987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[65, 88, 18, 39, 110, 12],⟨areaIndex (3,4,7),true,(167103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[66, 89, 19, 40, 107, 86, 79],⟨areaIndex (4,5,7),true,(212697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,3, true⟩,[63, 26, 104, 109, 71, 96],⟨areaIndex (1,3,8),false,(76073/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,9, true⟩,[64, 27, 105, 110, 69, 61],⟨areaIndex (1,8,9),false,(56201/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[65, 28, 106, 111, 69, 90],⟨areaIndex (2,3,8),false,(486803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,7, true⟩,[66, 29, 107, 112, 8, 93, 41],⟨areaIndex (2,7,8),false,(2009/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[67, 30, 108, 113, 68, 60],⟨areaIndex (2,8,9),false,(402173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[9, 78, 111, 40, 112, 79, 38],⟨areaIndex (4,8,9),true,(47503/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[65, 14, 31, 101, 45, 92, 19],⟨areaIndex (2,7,8),true,(61377/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[5, 79, 99, 36, 105, 30, 83],⟨areaIndex (3,5,7),true,(46083/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(46083/125000)⟩, ⟨areaIndex (2,7,8),true,(61377/500000)⟩, ⟨areaIndex (4,8,9),true,(47503/250000)⟩,
   ⟨areaIndex (2,8,9),false,(402173/1000000)⟩, ⟨areaIndex (2,7,8),false,(2009/10000)⟩, ⟨areaIndex (2,3,8),false,(486803/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(56201/125000)⟩, ⟨areaIndex (1,3,8),false,(76073/200000)⟩, ⟨areaIndex (4,5,7),true,(212697/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(167103/1000000)⟩, ⟨areaIndex (2,5,7),false,(410987/1000000)⟩, ⟨areaIndex (3,7,9),true,(103033/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,5,9, true⟩,[6, 80, 100, 37, 101, 42],⟨areaIndex (5,7,9),true,(178059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[19, 1, 22, 99, 128, 30, 126],⟨areaIndex (0,1,7),true,(53877/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[20, 2, 23, 100, 125, 22],⟨areaIndex (0,2,7),true,(122851/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[21, 3, 24, 101, 78, 122],⟨areaIndex (0,3,7),false,(43263/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[22, 4, 25, 102, 29, 23],⟨areaIndex (1,2,7),true,(123551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[23, 5, 26, 103, 101, 96],⟨areaIndex (2,7,9),true,(101787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[24, 6, 27, 104, 24],⟨areaIndex (3,5,7),false,(257651/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[25, 38, 99, 22, 32, 26],⟨areaIndex (1,2,8),true,(29691/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[26, 39, 100, 23, 27, 114],⟨areaIndex (1,5,8),true,(33861/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[72, 50, 3, 103, 1, 112, 32],⟨areaIndex (1,7,8),true,(70941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[20, 91, 11, 102, 83, 23],⟨areaIndex (0,2,8),false,(320401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[21, 92, 12, 103, 33, 99, 20],⟨areaIndex (3,4,8),true,(168611/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(168611/1000000)⟩, ⟨areaIndex (0,2,8),false,(320401/1000000)⟩, ⟨areaIndex (1,7,8),true,(70941/500000)⟩,
   ⟨areaIndex (1,5,8),true,(33861/200000)⟩, ⟨areaIndex (1,2,8),true,(29691/200000)⟩, ⟨areaIndex (3,5,7),false,(257651/500000)⟩,
   ⟨areaIndex (2,7,9),true,(101787/1000000)⟩, ⟨areaIndex (1,2,7),true,(123551/1000000)⟩, ⟨areaIndex (0,3,7),false,(43263/100000)⟩,
   ⟨areaIndex (0,2,7),true,(122851/500000)⟩, ⟨areaIndex (0,1,7),true,(53877/250000)⟩, ⟨areaIndex (5,7,9),true,(178059/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[22, 93, 13, 104, 111, 12],⟨areaIndex (3,5,8),true,(266463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[23, 94, 14, 105, 108, 21],⟨areaIndex (4,5,8),true,(16863/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[24, 95, 15, 106, 105, 13],⟨areaIndex (5,8,9),true,(197333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,2, true⟩,[18, 95, 9, 16, 4, 87],⟨areaIndex (0,2,7),false,(188111/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[19, 96, 10, 17, 38, 4, 101],⟨areaIndex (3,4,7),true,(172269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[20, 97, 11, 18, 108, 2],⟨areaIndex (5,7,9),true,(105213/500000)⟩⟩,
   .regular ⟨.polynomial 0,[132, 19],⟨areaIndex (0,2,3),true,(180651/250000)⟩⟩, .regular ⟨.polynomial 1,[17, 132, 119],⟨areaIndex (0,1,9),true,(100377/250000)⟩⟩,
   .regular ⟨.polynomial 2,[17, 133, 14],⟨areaIndex (0,2,9),true,(440489/1000000)⟩⟩, .regular ⟨.polynomial 42,[138, 135, 35],⟨areaIndex (0,3,7),true,(342571/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[73, 134, 24],⟨areaIndex (0,4,9),true,(491/1250)⟩⟩, .regular ⟨.polynomial 44,[66, 135, 8],⟨areaIndex (0,5,9),true,(105251/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(105251/250000)⟩, ⟨areaIndex (0,4,9),true,(491/1250)⟩, ⟨areaIndex (0,3,7),true,(342571/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(440489/1000000)⟩, ⟨areaIndex (0,1,9),true,(100377/250000)⟩, ⟨areaIndex (0,2,3),true,(180651/250000)⟩,
   ⟨areaIndex (5,7,9),true,(105213/500000)⟩, ⟨areaIndex (3,4,7),true,(172269/1000000)⟩, ⟨areaIndex (0,2,7),false,(188111/500000)⟩,
   ⟨areaIndex (5,8,9),true,(197333/1000000)⟩, ⟨areaIndex (4,5,8),true,(16863/125000)⟩, ⟨areaIndex (3,5,8),true,(266463/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 45,[19, 129, 122],⟨areaIndex (1,2,3),true,(309551/1000000)⟩⟩, .regular ⟨.polynomial 46,[130, 125, 36],⟨areaIndex (1,3,9),true,(289033/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[17, 16, 107],⟨areaIndex (1,5,7),true,(404187/1000000)⟩⟩, .regular ⟨.polynomial 48,[17, 127, 107],⟨areaIndex (1,8,9),true,(163941/500000)⟩⟩,
   .regular ⟨.polynomial 4,[126, 122, 11],⟨areaIndex (2,3,4),true,(358269/1000000)⟩⟩, .regular ⟨.polynomial 49,[61, 121, 15],⟨areaIndex (2,4,5),true,(19177/50000)⟩⟩,
   .regular ⟨.polynomial 50,[122, 31, 111],⟨areaIndex (2,5,7),true,(154377/500000)⟩⟩, .regular ⟨.polynomial 51,[32, 25, 111],⟨areaIndex (2,8,9),true,(317541/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 144, 11, 149, 103],⟨areaIndex (0,2,8),true,(109133/500000)⟩⟩, .regular ⟨.polynomial 9,[14, 2, 53, 131, 51],⟨areaIndex (0,2,7),true,(131567/500000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 4, 53, 5, 52],⟨areaIndex (1,2,4),true,(48781/200000)⟩⟩, .regular ⟨.polynomial 11,[10, 4, 54, 133, 53],⟨areaIndex (1,2,7),true,(134709/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(134709/1000000)⟩, ⟨areaIndex (1,2,4),true,(48781/200000)⟩, ⟨areaIndex (0,2,7),true,(131567/500000)⟩,
   ⟨areaIndex (0,2,8),true,(109133/500000)⟩, ⟨areaIndex (2,8,9),true,(317541/1000000)⟩, ⟨areaIndex (2,5,7),true,(154377/500000)⟩,
   ⟨areaIndex (2,4,5),true,(19177/50000)⟩, ⟨areaIndex (2,3,4),true,(358269/1000000)⟩, ⟨areaIndex (1,8,9),true,(163941/500000)⟩,
   ⟨areaIndex (1,5,7),true,(404187/1000000)⟩, ⟨areaIndex (1,3,9),true,(289033/1000000)⟩, ⟨areaIndex (1,2,3),true,(309551/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 12,[134, 127, 132, 5, 54],⟨areaIndex (2,7,9),true,(51409/500000)⟩⟩, .regular ⟨.polynomial 53,[12, 125, 143, 8, 55],⟨areaIndex (1,3,4),true,(361129/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[163, 129, 14, 57, 104],⟨areaIndex (0,2,5),true,(19813/100000)⟩⟩, .regular ⟨.polynomial 14,[58, 26, 145, 131, 57],⟨areaIndex (1,5,8),true,(10597/62500)⟩⟩,
   .regular ⟨.polynomial 55,[59, 124, 146, 131, 58],⟨areaIndex (1,5,9),true,(44627/62500)⟩⟩, .regular ⟨.polynomial 56,[133, 23, 132, 122, 51],⟨areaIndex (5,8,9),true,(204657/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[159, 14, 154, 82, 97],⟨areaIndex (0,1,8),true,(41181/250000)⟩⟩, .regular ⟨.polynomial 15,[10, 124, 157, 135, 47],⟨areaIndex (0,5,8),true,(14409/100000)⟩⟩,
   .regular ⟨.polynomial 58,[71, 144, 157, 18, 120],⟨areaIndex (3,7,9),true,(104607/1000000)⟩⟩, .regular ⟨.polynomial 59,[136, 125, 8, 3, 48],⟨areaIndex (5,7,9),true,(53201/250000)⟩⟩,
   .regular ⟨.polynomial 60,[17, 2, 134, 13, 16, 163, 64],⟨areaIndex (0,4,8),true,(59311/500000)⟩⟩, .regular ⟨.polynomial 61,[146, 161, 16, 164, 145, 3, 40],⟨areaIndex (0,2,8),true,(113857/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(113857/500000)⟩, ⟨areaIndex (0,4,8),true,(59311/500000)⟩, ⟨areaIndex (5,7,9),true,(53201/250000)⟩,
   ⟨areaIndex (3,7,9),true,(104607/1000000)⟩, ⟨areaIndex (0,5,8),true,(14409/100000)⟩, ⟨areaIndex (0,1,8),true,(41181/250000)⟩,
   ⟨areaIndex (5,8,9),true,(204657/1000000)⟩, ⟨areaIndex (1,5,9),true,(44627/62500)⟩, ⟨areaIndex (1,5,8),true,(10597/62500)⟩,
   ⟨areaIndex (0,2,5),true,(19813/100000)⟩, ⟨areaIndex (1,3,4),true,(361129/1000000)⟩, ⟨areaIndex (2,7,9),true,(51409/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 62,[13, 161, 142, 28, 12, 25, 120],⟨areaIndex (1,4,7),true,(12333/62500)⟩⟩, .regular ⟨.polynomial 21,[22, 161, 130, 29, 9, 162, 119],⟨areaIndex (1,7,8),true,(7129/50000)⟩⟩,
   .regular ⟨.polynomial 22,[21, 163, 144, 77, 148, 27, 122],⟨areaIndex (3,4,7),true,(36679/200000)⟩⟩, .regular ⟨.polynomial 63,[150, 164, 20, 78, 149, 27, 123],⟨areaIndex (3,5,7),true,(80707/200000)⟩⟩,
   .regular ⟨.polynomial 63,[151, 165, 21, 79, 150, 28, 45],⟨areaIndex (0,2,9),true,(89639/200000)⟩⟩, .regular ⟨.polynomial 23,[22, 165, 134, 0, 145, 166, 123],⟨areaIndex (2,7,8),true,(62131/500000)⟩⟩,
   .regular ⟨.polynomial 64,[32, 157, 168, 16, 171, 5, 132],⟨areaIndex (3,7,8),true,(79787/500000)⟩⟩, .regular ⟨.polynomial 24,[172, 157, 167, 17, 82, 158, 133],⟨areaIndex (3,8,9),true,(206109/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[173, 15, 168, 162, 111, 133, 127],⟨areaIndex (1,5,8),true,(171/1000)⟩⟩, .regular ⟨.polynomial 65,[145, 29, 141, 160, 142, 0, 64],⟨areaIndex (4,5,9),true,(18087/100000)⟩⟩,
   .regular ⟨.polynomial 66,[139, 39, 172, 157, 14, 156, 63],⟨areaIndex (0,5,7),true,(80027/250000)⟩⟩, .regular ⟨.polynomial 67,[159, 20, 172, 78, 39, 28, 120],⟨areaIndex (0,1,7),true,(8847/40000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(8847/40000)⟩, ⟨areaIndex (0,5,7),true,(80027/250000)⟩, ⟨areaIndex (4,5,9),true,(18087/100000)⟩,
   ⟨areaIndex (1,5,8),true,(171/1000)⟩, ⟨areaIndex (3,8,9),true,(206109/1000000)⟩, ⟨areaIndex (3,7,8),true,(79787/500000)⟩,
   ⟨areaIndex (2,7,8),true,(62131/500000)⟩, ⟨areaIndex (0,2,9),true,(89639/200000)⟩, ⟨areaIndex (3,5,7),true,(80707/200000)⟩,
   ⟨areaIndex (3,4,7),true,(36679/200000)⟩, ⟨areaIndex (1,7,8),true,(7129/50000)⟩, ⟨areaIndex (1,4,7),true,(12333/62500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 68,[22, 152, 48, 79, 163, 159, 77],⟨areaIndex (1,3,8),true,(242751/1000000)⟩⟩, .regular ⟨.polynomial 68,[23, 153, 49, 80, 164, 160, 68],⟨areaIndex (2,4,5),true,(412893/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[189, 50, 37, 15, 43, 165, 141],⟨areaIndex (2,4,8),true,(86329/500000)⟩⟩, .regular ⟨.polynomial 27,[44, 144, 161, 19, 41, 155, 47],⟨areaIndex (3,5,8),true,(298923/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[26, 144, 52, 164, 167, 19, 71],⟨areaIndex (4,7,9),true,(155099/1000000)⟩⟩, .regular ⟨.polynomial 70,[36, 23, 153, 33, 3, 9, 83],⟨areaIndex (4,8,9),true,(103613/500000)⟩⟩,
   .regular ⟨.polynomial 71,[47, 139, 84],⟨areaIndex (0,3,5),false,(613383/1000000)⟩⟩, .regular ⟨.polynomial 72,[63, 8, 15],⟨areaIndex (0,3,5),true,(291013/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[185, 182, 13],⟨areaIndex (0,3,7),true,(172787/500000)⟩⟩, .regular ⟨.polynomial 31,[186, 181, 13],⟨areaIndex (0,3,9),true,(392109/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[23, 182, 4],⟨areaIndex (0,4,9),true,(13089/31250)⟩⟩, .regular ⟨.polynomial 32,[27, 185, 152],⟨areaIndex (0,5,7),true,(33009/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(33009/100000)⟩, ⟨areaIndex (0,4,9),true,(13089/31250)⟩, ⟨areaIndex (0,3,9),true,(392109/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(172787/500000)⟩, ⟨areaIndex (0,3,5),true,(291013/1000000)⟩, ⟨areaIndex (0,3,5),false,(613383/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(103613/500000)⟩, ⟨areaIndex (4,7,9),true,(155099/1000000)⟩, ⟨areaIndex (3,5,8),true,(298923/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(86329/500000)⟩, ⟨areaIndex (2,4,5),true,(412893/1000000)⟩, ⟨areaIndex (1,3,8),true,(242751/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 33,[36, 177, 170],⟨areaIndex (1,2,3),true,(320709/1000000)⟩⟩, .regular ⟨.polynomial 74,[178, 173, 28],⟨areaIndex (1,3,9),true,(290607/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[24, 174, 154],⟨areaIndex (1,8,9),true,(16429/50000)⟩⟩, .regular ⟨.polynomial 36,[173, 169, 24],⟨areaIndex (2,3,4),true,(73879/200000)⟩⟩,
   .regular ⟨.polynomial 37,[168, 22, 157],⟨areaIndex (2,5,7),true,(155131/500000)⟩⟩, .regular ⟨.polynomial 39,[4],⟨areaIndex (1,2,5),true,(320709/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[2],⟨areaIndex (2,4,5),false,(126121/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[157, 182, 32, 36, 60, 6, 3],⟨areaIndex (2,3,8),true,(203579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[158, 183, 33, 37, 46, 44, 174],⟨areaIndex (2,7,8),true,(132553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[159, 184, 34, 38, 12, 186, 30],⟨areaIndex (3,7,8),true,(166087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,9, true⟩,[158, 182, 195, 22, 12, 8],⟨areaIndex (3,7,9),true,(1674/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[158, 181, 14, 49, 158],⟨areaIndex (0,2,7),false,(368649/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(368649/1000000)⟩, ⟨areaIndex (3,7,9),true,(1674/15625)⟩, ⟨areaIndex (3,7,8),true,(166087/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(132553/1000000)⟩, ⟨areaIndex (2,3,8),true,(203579/500000)⟩, ⟨areaIndex (2,4,5),false,(126121/200000)⟩,
   ⟨areaIndex (1,2,5),true,(320709/1000000)⟩, ⟨areaIndex (2,5,7),true,(155131/500000)⟩, ⟨areaIndex (2,3,4),true,(73879/200000)⟩,
   ⟨areaIndex (1,8,9),true,(16429/50000)⟩, ⟨areaIndex (1,3,9),true,(290607/1000000)⟩, ⟨areaIndex (1,2,3),true,(320709/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[159, 182, 15, 50, 157, 17],⟨areaIndex (0,5,7),false,(18551/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[160, 183, 16, 51, 46, 103],⟨areaIndex (2,5,7),false,(391389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[161, 184, 17, 52, 202, 24, 174],⟨areaIndex (4,5,7),true,(57607/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[162, 7, 204, 39, 162],⟨areaIndex (0,2,8),false,(61413/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[163, 8, 205, 40, 18, 184],⟨areaIndex (3,8,9),true,(208491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, true⟩,[85, 7, 203, 206, 168, 194],⟨areaIndex (1,3,8),false,(374903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[86, 8, 204, 207, 6, 188],⟨areaIndex (2,7,8),false,(38033/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[6, 172, 205, 47, 20, 33, 26],⟨areaIndex (4,8,9),true,(42631/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[110, 40, 15, 190, 167, 24],⟨areaIndex (0,3,7),false,(104621/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[111, 41, 16, 191, 20, 15],⟨areaIndex (1,2,7),true,(14259/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[112, 42, 17, 192, 190, 185],⟨areaIndex (2,7,9),true,(25743/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[113, 43, 18, 193, 113],⟨areaIndex (3,5,7),false,(251869/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(251869/500000)⟩, ⟨areaIndex (2,7,9),true,(25743/250000)⟩, ⟨areaIndex (1,2,7),true,(14259/100000)⟩,
   ⟨areaIndex (0,3,7),false,(104621/250000)⟩, ⟨areaIndex (4,8,9),true,(42631/200000)⟩, ⟨areaIndex (2,7,8),false,(38033/200000)⟩,
   ⟨areaIndex (1,3,8),false,(374903/1000000)⟩, ⟨areaIndex (3,8,9),true,(208491/1000000)⟩, ⟨areaIndex (0,2,8),false,(61413/200000)⟩,
   ⟨areaIndex (4,5,7),true,(57607/250000)⟩, ⟨areaIndex (2,5,7),false,(391389/1000000)⟩, ⟨areaIndex (0,5,7),false,(18551/40000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[114, 32, 188, 16, 23, 18],⟨areaIndex (1,2,8),true,(44213/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[115, 33, 189, 17, 19, 203],⟨areaIndex (1,5,8),true,(239/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[116, 34, 190, 18, 116],⟨areaIndex (3,5,8),false,(203421/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[162, 34, 4, 193, 2, 202, 24],⟨areaIndex (1,7,8),true,(155951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,5, false⟩,[14, 181, 19, 192, 14],⟨areaIndex (2,5,8),false,(41459/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[15, 182, 20, 193, 25, 189, 50],⟨areaIndex (3,4,8),true,(90077/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[16, 183, 21, 194, 40, 15],⟨areaIndex (4,5,8),true,(76431/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[17, 184, 22, 195, 194, 57],⟨areaIndex (5,8,9),true,(21547/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[107, 184, 9, 23, 195, 0],⟨areaIndex (5,7,9),true,(215651/1000000)⟩⟩, .regular ⟨.polynomial 0,[219, 24],⟨areaIndex (0,2,3),true,(732403/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[223, 220, 24],⟨areaIndex (0,3,7),true,(352087/1000000)⟩⟩, .regular ⟨.polynomial 3,[224, 219, 18],⟨areaIndex (0,3,9),true,(394491/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(394491/1000000)⟩, ⟨areaIndex (0,3,7),true,(352087/1000000)⟩, ⟨areaIndex (0,2,3),true,(732403/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(215651/1000000)⟩, ⟨areaIndex (5,8,9),true,(21547/100000)⟩, ⟨areaIndex (4,5,8),true,(76431/500000)⟩,
   ⟨areaIndex (3,4,8),true,(90077/500000)⟩, ⟨areaIndex (2,5,8),false,(41459/250000)⟩, ⟨areaIndex (1,7,8),true,(155951/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(203421/500000)⟩, ⟨areaIndex (1,5,8),true,(239/1250)⟩, ⟨areaIndex (1,2,8),true,(44213/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 43,[61, 220, 16],⟨areaIndex (0,4,9),true,(424777/1000000)⟩⟩, .regular ⟨.polynomial 44,[65, 221, 5],⟨areaIndex (0,5,9),true,(5657/12500)⟩⟩,
   .regular ⟨.polynomial 45,[16, 215, 208],⟨areaIndex (1,2,3),true,(32859/100000)⟩⟩, .regular ⟨.polynomial 75,[214, 13, 8],⟨areaIndex (1,4,5),true,(218531/500000)⟩⟩,
   .regular ⟨.polynomial 48,[12, 212, 192],⟨areaIndex (1,8,9),true,(341951/1000000)⟩⟩, .regular ⟨.polynomial 49,[50, 205, 10],⟨areaIndex (2,4,5),true,(10463/25000)⟩⟩,
   .regular ⟨.polynomial 50,[206, 33, 195],⟨areaIndex (2,5,7),true,(318553/1000000)⟩⟩, .regular ⟨.polynomial 51,[34, 20, 195],⟨areaIndex (2,8,9),true,(13141/40000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 1, 38, 214, 134],⟨areaIndex (1,2,7),true,(14829/100000)⟩⟩, .regular ⟨.polynomial 53,[6, 205, 223, 41, 135],⟨areaIndex (1,3,4),true,(37331/100000)⟩⟩,
   .regular ⟨.polynomial 76,[8, 6, 195, 178, 184],⟨areaIndex (0,4,5),true,(30199/250000)⟩⟩, .regular ⟨.polynomial 56,[211, 14, 210, 200, 33],⟨areaIndex (5,8,9),true,(108073/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(108073/500000)⟩, ⟨areaIndex (0,4,5),true,(30199/250000)⟩, ⟨areaIndex (1,3,4),true,(37331/100000)⟩,
   ⟨areaIndex (1,2,7),true,(14829/100000)⟩, ⟨areaIndex (2,8,9),true,(13141/40000)⟩, ⟨areaIndex (2,5,7),true,(318553/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(10463/25000)⟩, ⟨areaIndex (1,8,9),true,(341951/1000000)⟩, ⟨areaIndex (1,4,5),true,(218531/500000)⟩,
   ⟨areaIndex (1,2,3),true,(32859/100000)⟩, ⟨areaIndex (0,5,9),true,(5657/12500)⟩, ⟨areaIndex (0,4,9),true,(424777/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 77,[218, 15, 5, 37, 24],⟨areaIndex (2,7,9),true,(107563/1000000)⟩⟩, .regular ⟨.polynomial 57,[238, 8, 233, 60, 176],⟨areaIndex (0,1,8),true,(3513/20000)⟩⟩,
   .regular ⟨.polynomial 78,[239, 6, 234, 42, 34],⟨areaIndex (3,8,9),true,(111407/500000)⟩⟩, .regular ⟨.polynomial 15,[75, 204, 237, 215, 32],⟨areaIndex (0,5,8),true,(39211/250000)⟩⟩,
   .regular ⟨.polynomial 79,[227, 60, 26, 22, 34],⟨areaIndex (4,5,8),true,(16603/100000)⟩⟩, .regular ⟨.polynomial 59,[216, 205, 4, 5, 128],⟨areaIndex (5,7,9),true,(54573/250000)⟩⟩,
   .regular ⟨.polynomial 60,[50, 2, 214, 78, 12, 243, 144],⟨areaIndex (0,4,8),true,(6507/50000)⟩⟩, .regular ⟨.polynomial 61,[226, 241, 12, 244, 225, 3, 31],⟨areaIndex (0,2,8),true,(47421/200000)⟩⟩,
   .regular ⟨.polynomial 22,[52, 241, 222, 20, 226, 19, 200],⟨areaIndex (3,4,7),true,(193149/1000000)⟩⟩, .regular ⟨.polynomial 63,[228, 242, 14, 21, 227, 19, 201],⟨areaIndex (3,5,7),true,(424547/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[228, 242, 49, 22, 50, 243, 202],⟨areaIndex (3,7,8),true,(172637/1000000)⟩⟩, .regular ⟨.polynomial 68,[13, 223, 29, 53, 234, 230, 52],⟨areaIndex (1,3,8),true,(26597/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(26597/100000)⟩, ⟨areaIndex (3,7,8),true,(172637/1000000)⟩, ⟨areaIndex (3,5,7),true,(424547/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(193149/1000000)⟩, ⟨areaIndex (0,2,8),true,(47421/200000)⟩, ⟨areaIndex (0,4,8),true,(6507/50000)⟩,
   ⟨areaIndex (5,7,9),true,(54573/250000)⟩, ⟨areaIndex (4,5,8),true,(16603/100000)⟩, ⟨areaIndex (0,5,8),true,(39211/250000)⟩,
   ⟨areaIndex (3,8,9),true,(111407/500000)⟩, ⟨areaIndex (0,1,8),true,(3513/20000)⟩, ⟨areaIndex (2,7,9),true,(107563/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 81,[237, 224, 1, 54, 0, 17, 150],⟨areaIndex (1,7,8),true,(20499/125000)⟩⟩, .regular ⟨.polynomial 82,[22, 8, 232, 236, 55, 31, 202],⟨areaIndex (2,4,8),true,(38029/200000)⟩⟩,
   .regular ⟨.polynomial 27,[28, 215, 232, 10, 27, 226, 35],⟨areaIndex (0,2,7),true,(70939/250000)⟩⟩, .regular ⟨.polynomial 27,[29, 216, 233, 11, 28, 227, 51],⟨areaIndex (3,5,8),true,(156577/500000)⟩⟩,
   .regular ⟨.polynomial 83,[8, 253, 56],⟨areaIndex (0,2,3),true,(737263/1000000)⟩⟩, .regular ⟨.polynomial 84,[9, 13, 36],⟨areaIndex (0,2,5),true,(228113/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[45, 66, 8],⟨areaIndex (0,3,5),true,(336153/1000000)⟩⟩, .regular ⟨.polynomial 30,[256, 253, 8],⟨areaIndex (0,3,7),true,(358637/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[257, 252, 17],⟨areaIndex (0,3,9),true,(204407/500000)⟩⟩, .regular ⟨.polynomial 33,[24, 246, 239],⟨areaIndex (1,2,3),true,(33429/100000)⟩⟩,
   .regular ⟨.polynomial 35,[9, 242, 222],⟨areaIndex (1,8,9),true,(43749/125000)⟩⟩, .regular ⟨.polynomial 36,[241, 237, 14],⟨areaIndex (2,3,4),true,(379149/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(379149/1000000)⟩, ⟨areaIndex (1,8,9),true,(43749/125000)⟩, ⟨areaIndex (1,2,3),true,(33429/100000)⟩,
   ⟨areaIndex (0,3,9),true,(204407/500000)⟩, ⟨areaIndex (0,3,7),true,(358637/1000000)⟩, ⟨areaIndex (0,3,5),true,(336153/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(228113/1000000)⟩, ⟨areaIndex (0,2,3),true,(737263/1000000)⟩, ⟨areaIndex (3,5,8),true,(156577/500000)⟩,
   ⟨areaIndex (0,2,7),true,(70939/250000)⟩, ⟨areaIndex (2,4,8),true,(38029/200000)⟩, ⟨areaIndex (1,7,8),true,(20499/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 85,[242, 29, 14],⟨areaIndex (2,3,5),true,(8361/10000)⟩⟩, .regular ⟨.polynomial 85,[163, 243, 30],⟨areaIndex (3,5,7),false,(495447/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[12, 238, 21],⟨areaIndex (2,4,5),true,(17967/40000)⟩⟩, .regular ⟨.polynomial 39,[5],⟨areaIndex (1,2,5),true,(33429/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[226, 251, 21, 26, 11, 6, 4],⟨areaIndex (2,3,8),true,(210331/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[227, 252, 22, 27, 14, 32, 243],⟨areaIndex (2,7,8),true,(70243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[228, 253, 23, 28, 10, 255, 21],⟨areaIndex (3,7,8),true,(21693/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[226, 249, 11, 16, 226],⟨areaIndex (0,2,7),false,(177793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[227, 250, 12, 17, 14, 170],⟨areaIndex (2,5,7),false,(373257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[228, 251, 13, 18, 34, 6, 241],⟨areaIndex (4,5,7),true,(50889/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[229, 5, 271, 26, 229],⟨areaIndex (0,2,8),false,(293561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[230, 6, 272, 27, 14, 251],⟨areaIndex (3,8,9),true,(55939/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(55939/250000)⟩, ⟨areaIndex (0,2,8),false,(293561/1000000)⟩, ⟨areaIndex (4,5,7),true,(50889/200000)⟩,
   ⟨areaIndex (2,5,7),false,(373257/1000000)⟩, ⟨areaIndex (0,2,7),false,(177793/500000)⟩, ⟨areaIndex (3,7,8),true,(21693/125000)⟩,
   ⟨areaIndex (2,7,8),true,(70243/500000)⟩, ⟨areaIndex (2,3,8),true,(210331/500000)⟩, ⟨areaIndex (1,2,5),true,(33429/100000)⟩,
   ⟨areaIndex (2,4,5),true,(17967/40000)⟩, ⟨areaIndex (3,5,7),false,(495447/1000000)⟩, ⟨areaIndex (2,3,5),true,(8361/10000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,1,3, true⟩,[63, 5, 270, 273, 235, 261],⟨areaIndex (1,3,8),false,(1138/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[64, 6, 271, 274, 5, 255],⟨areaIndex (2,7,8),false,(283/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[176, 28, 43, 256, 233, 19],⟨areaIndex (0,3,7),false,(101619/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[177, 29, 44, 257, 17, 11],⟨areaIndex (1,2,7),true,(37921/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[178, 24, 252, 11, 18, 12],⟨areaIndex (1,2,8),true,(94659/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[179, 25, 253, 12, 179],⟨areaIndex (3,5,8),false,(196669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,5, false⟩,[9, 243, 12, 254, 9],⟨areaIndex (2,5,8),false,(139771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[10, 244, 13, 255, 19, 251, 34],⟨areaIndex (3,4,8),true,(189249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[11, 245, 14, 256, 17, 10],⟨areaIndex (4,5,8),true,(10957/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[12, 246, 15, 257, 256, 39],⟨areaIndex (5,8,9),true,(28413/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,8, true⟩,[169, 246, 45, 16, 5, 23],⟨areaIndex (1,7,8),true,(41509/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,8, false⟩,[170, 247, 46, 17, 18, 11],⟨areaIndex (3,7,8),true,(175437/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(175437/1000000)⟩, ⟨areaIndex (1,7,8),true,(41509/250000)⟩, ⟨areaIndex (5,8,9),true,(28413/125000)⟩,
   ⟨areaIndex (4,5,8),true,(10957/62500)⟩, ⟨areaIndex (3,4,8),true,(189249/1000000)⟩, ⟨areaIndex (2,5,8),false,(139771/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(196669/500000)⟩, ⟨areaIndex (1,2,8),true,(94659/500000)⟩, ⟨areaIndex (1,2,7),true,(37921/250000)⟩,
   ⟨areaIndex (0,3,7),false,(101619/250000)⟩, ⟨areaIndex (2,7,8),false,(283/1600)⟩, ⟨areaIndex (1,3,8),false,(1138/3125)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 87,[40, 285, 19],⟨areaIndex (0,2,3),true,(750767/1000000)⟩⟩, .regular ⟨.polynomial 42,[286, 283, 1],⟨areaIndex (0,3,7),true,(361437/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 287, 284],⟨areaIndex (3,7,8),false,(55119/250000)⟩⟩, .regular ⟨.polynomial 3,[288, 283, 15],⟨areaIndex (0,3,9),true,(102439/250000)⟩⟩,
   .regular ⟨.polynomial 44,[48, 284, 6],⟨areaIndex (0,5,9),true,(119287/250000)⟩⟩, .regular ⟨.polynomial 45,[13, 278, 271],⟨areaIndex (1,2,3),true,(84421/250000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 274, 254],⟨areaIndex (1,8,9),true,(88009/250000)⟩⟩, .regular ⟨.polynomial 49,[41, 267, 10],⟨areaIndex (2,4,5),true,(458457/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[268, 26, 257],⟨areaIndex (2,5,7),true,(163243/500000)⟩⟩, .regular ⟨.polynomial 51,[27, 56, 257],⟨areaIndex (2,8,9),true,(341049/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 1, 30, 276, 196],⟨areaIndex (1,2,7),true,(15583/100000)⟩⟩, .regular ⟨.polynomial 53,[5, 267, 285, 35, 197],⟨areaIndex (1,3,4),true,(38321/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(38321/100000)⟩, ⟨areaIndex (1,2,7),true,(15583/100000)⟩, ⟨areaIndex (2,8,9),true,(341049/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(163243/500000)⟩, ⟨areaIndex (2,4,5),true,(458457/1000000)⟩, ⟨areaIndex (1,8,9),true,(88009/250000)⟩,
   ⟨areaIndex (1,2,3),true,(84421/250000)⟩, ⟨areaIndex (0,5,9),true,(119287/250000)⟩, ⟨areaIndex (0,3,9),true,(102439/250000)⟩,
   ⟨areaIndex (3,7,8),false,(55119/250000)⟩, ⟨areaIndex (0,3,7),true,(361437/1000000)⟩, ⟨areaIndex (0,2,3),true,(750767/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 57,[297, 5, 292, 48, 235],⟨areaIndex (0,1,8),true,(37131/200000)⟩⟩, .regular ⟨.polynomial 88,[298, 31, 295, 32, 26],⟨areaIndex (3,7,8),true,(177771/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[299, 4, 294, 33, 27],⟨areaIndex (3,8,9),true,(241309/1000000)⟩⟩, .regular ⟨.polynomial 15,[55, 264, 297, 275, 25],⟨areaIndex (0,5,8),true,(173567/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[35, 265, 276, 2, 22],⟨areaIndex (2,7,8),true,(35373/250000)⟩⟩, .regular ⟨.polynomial 89,[36, 266, 277, 3, 27],⟨areaIndex (3,5,8),true,(314653/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[0, 266, 3, 267, 15],⟨areaIndex (5,8,9),true,(14657/62500)⟩⟩, .regular ⟨.polynomial 60,[43, 3, 275, 59, 11, 304, 205],⟨areaIndex (0,4,8),true,(1151/8000)⟩⟩,
   .regular ⟨.polynomial 61,[43, 302, 11, 305, 286, 4, 42],⟨areaIndex (0,2,8),true,(31351/125000)⟩⟩, .regular ⟨.polynomial 63,[44, 302, 12, 17, 287, 16, 261],⟨areaIndex (3,5,7),true,(447139/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[44, 262, 45, 303, 288, 17, 13],⟨areaIndex (0,3,9),false,(12361/25000)⟩⟩, .regular ⟨.polynomial 80,[289, 303, 6, 19, 42, 304, 263],⟨areaIndex (3,7,8),true,(92383/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(92383/500000)⟩, ⟨areaIndex (0,3,9),false,(12361/25000)⟩, ⟨areaIndex (3,5,7),true,(447139/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(31351/125000)⟩, ⟨areaIndex (0,4,8),true,(1151/8000)⟩, ⟨areaIndex (5,8,9),true,(14657/62500)⟩,
   ⟨areaIndex (3,5,8),true,(314653/1000000)⟩, ⟨areaIndex (2,7,8),true,(35373/250000)⟩, ⟨areaIndex (0,5,8),true,(173567/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(241309/1000000)⟩, ⟨areaIndex (3,7,8),true,(177771/1000000)⟩, ⟨areaIndex (0,1,8),true,(37131/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 68,[12, 284, 28, 44, 295, 47, 35],⟨areaIndex (2,4,5),true,(121279/250000)⟩⟩, .regular ⟨.polynomial 27,[24, 274, 291, 9, 23, 285, 31],⟨areaIndex (0,2,7),true,(76001/250000)⟩⟩,
   .regular ⟨.polynomial 27,[25, 275, 292, 10, 24, 286, 42],⟨areaIndex (3,5,8),true,(8407/25000)⟩⟩, .regular ⟨.polynomial 70,[51, 8, 283, 17, 2, 12, 213],⟨areaIndex (4,8,9),true,(262067/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[52, 276, 290, 13, 294, 0, 199],⟨areaIndex (3,4,7),true,(102039/500000)⟩⟩, .regular ⟨.polynomial 92,[52, 277, 20, 14, 295, 10, 51],⟨areaIndex (2,8,9),true,(359979/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[9, 315, 49],⟨areaIndex (0,2,3),true,(76447/100000)⟩⟩, .regular ⟨.polynomial 83,[274, 10, 316],⟨areaIndex (2,3,8),false,(92683/200000)⟩⟩,
   .regular ⟨.polynomial 84,[11, 16, 37],⟨areaIndex (0,2,5),true,(71151/250000)⟩⟩, .regular ⟨.polynomial 30,[318, 315, 9],⟨areaIndex (0,3,7),true,(185383/500000)⟩⟩,
   .regular ⟨.polynomial 31,[319, 314, 19],⟨areaIndex (0,3,9),true,(427309/1000000)⟩⟩, .regular ⟨.polynomial 33,[24, 308, 301],⟨areaIndex (1,2,3),true,(34183/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(34183/100000)⟩, ⟨areaIndex (0,3,9),true,(427309/1000000)⟩, ⟨areaIndex (0,3,7),true,(185383/500000)⟩,
   ⟨areaIndex (0,2,5),true,(71151/250000)⟩, ⟨areaIndex (2,3,8),false,(92683/200000)⟩, ⟨areaIndex (0,2,3),true,(76447/100000)⟩,
   ⟨areaIndex (2,8,9),true,(359979/1000000)⟩, ⟨areaIndex (3,4,7),true,(102039/500000)⟩, ⟨areaIndex (4,8,9),true,(262067/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(8407/25000)⟩, ⟨areaIndex (0,2,7),true,(76001/250000)⟩, ⟨areaIndex (2,4,5),true,(121279/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 36,[302, 298, 7],⟨areaIndex (2,3,4),true,(195039/500000)⟩⟩, .regular ⟨.polynomial 85,[303, 28, 15],⟨areaIndex (2,3,5),true,(6933/8000)⟩⟩,
   .regular ⟨.polynomial 93,[6, 8, 23],⟨areaIndex (2,3,9),true,(137873/1000000)⟩⟩, .regular ⟨.polynomial 37,[299, 22, 288],⟨areaIndex (2,5,7),true,(81873/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[286, 311, 20, 27, 9, 4, 3],⟨areaIndex (2,3,8),true,(216869/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[287, 312, 21, 28, 15, 30, 303],⟨areaIndex (2,7,8),true,(2306/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[285, 308, 8, 16, 9, 228],⟨areaIndex (2,5,7),false,(353121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[286, 2, 328, 22, 286],⟨areaIndex (0,2,8),false,(56097/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[287, 3, 329, 23, 9, 5],⟨areaIndex (3,8,9),true,(122743/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[22, 0, 325, 330, 285, 277],⟨areaIndex (2,8,9),false,(200891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,8, false⟩,[232, 24, 6, 312, 2, 331, 30],⟨areaIndex (0,7,8),false,(49537/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[233, 25, 7, 313, 8, 306],⟨areaIndex (2,7,9),true,(120941/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(120941/1000000)⟩, ⟨areaIndex (0,7,8),false,(49537/500000)⟩, ⟨areaIndex (2,8,9),false,(200891/500000)⟩,
   ⟨areaIndex (3,8,9),true,(122743/500000)⟩, ⟨areaIndex (0,2,8),false,(56097/200000)⟩, ⟨areaIndex (2,5,7),false,(353121/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(2306/15625)⟩, ⟨areaIndex (2,3,8),true,(216869/500000)⟩, ⟨areaIndex (2,5,7),true,(81873/250000)⟩,
   ⟨areaIndex (2,3,9),true,(137873/1000000)⟩, ⟨areaIndex (2,3,5),true,(6933/8000)⟩, ⟨areaIndex (2,3,4),true,(195039/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[234, 26, 8, 314, 234],⟨areaIndex (3,5,7),false,(121627/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[235, 22, 309, 8, 235],⟨areaIndex (3,5,8),false,(190131/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[7, 299, 8, 310, 12, 28],⟨areaIndex (3,5,8),true,(173/500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,7, false⟩,[8, 300, 9, 311, 317, 2],⟨areaIndex (3,7,8),false,(51439/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,8, false⟩,[6, 300, 4, 10, 11, 7],⟨areaIndex (3,7,8),true,(190569/1000000)⟩⟩, .regular ⟨.polynomial 42,[338, 335, 0],⟨areaIndex (0,3,7),true,(376569/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[13, 314, 3],⟨areaIndex (2,3,5),true,(436369/500000)⟩⟩, .regular ⟨.polynomial 50,[315, 13, 304],⟨areaIndex (2,5,7),true,(20849/62500)⟩⟩,
   .regular ⟨.polynomial 95,[2, 336, 341, 337, 9],⟨areaIndex (0,3,9),true,(22039/50000)⟩⟩, .regular ⟨.polynomial 13,[300, 7, 342, 2, 16],⟨areaIndex (0,3,5),false,(520571/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[1, 3, 0, 290, 301],⟨areaIndex (3,5,9),true,(323117/1000000)⟩⟩, .regular ⟨.polynomial 97,[325, 308, 3, 6, 10],⟨areaIndex (2,7,8),true,(29689/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(29689/200000)⟩, ⟨areaIndex (3,5,9),true,(323117/1000000)⟩, ⟨areaIndex (0,3,5),false,(520571/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(22039/50000)⟩, ⟨areaIndex (2,5,7),true,(20849/62500)⟩, ⟨areaIndex (2,3,5),true,(436369/500000)⟩,
   ⟨areaIndex (0,3,7),true,(376569/1000000)⟩, ⟨areaIndex (3,7,8),true,(190569/1000000)⟩, ⟨areaIndex (3,7,8),false,(51439/250000)⟩,
   ⟨areaIndex (3,5,8),true,(173/500)⟩, ⟨areaIndex (3,5,8),false,(190131/500000)⟩, ⟨areaIndex (3,5,7),false,(121627/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 88,[345, 0, 342, 19, 16],⟨areaIndex (3,7,8),true,(193033/1000000)⟩⟩, .regular ⟨.polynomial 98,[346, 309, 341, 0, 14],⟨areaIndex (3,8,9),true,(16781/62500)⟩⟩,
   .regular ⟨.polynomial 89,[21, 311, 322, 1, 12],⟨areaIndex (2,7,8),true,(19161/125000)⟩⟩, .regular ⟨.polynomial 99,[22, 311, 0, 1, 11],⟨areaIndex (2,8,9),true,(15843/40000)⟩⟩,
   .regular ⟨.polynomial 99,[18, 12, 23, 312, 2],⟨areaIndex (2,7,8),false,(78831/500000)⟩⟩, .regular ⟨.polynomial 99,[19, 13, 24, 313, 2],⟨areaIndex (3,8,9),false,(276157/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[326, 314, 2, 315, 1],⟨areaIndex (5,8,9),true,(28849/100000)⟩⟩, .regular ⟨.polynomial 100,[10, 0, 347, 8, 1],⟨areaIndex (0,5,9),true,(569279/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[19, 308, 12, 11, 334, 0, 349],⟨areaIndex (2,3,5),false,(168739/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(168739/200000)⟩, ⟨areaIndex (0,5,9),true,(569279/1000000)⟩, ⟨areaIndex (5,8,9),true,(28849/100000)⟩,
   ⟨areaIndex (3,8,9),false,(276157/1000000)⟩, ⟨areaIndex (2,7,8),false,(78831/500000)⟩, ⟨areaIndex (2,8,9),true,(15843/40000)⟩,
   ⟨areaIndex (2,7,8),true,(19161/125000)⟩, ⟨areaIndex (3,8,9),true,(16781/62500)⟩, ⟨areaIndex (3,7,8),true,(193033/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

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
  exact false_of_endpoints (l := 14) (u := 0)
    (index := areaIndex (2,3,5)) (low := (436369/500000))
    (high := (168739/200000)) hb25
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmmpmppmStage1
