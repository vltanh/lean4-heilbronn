module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmHHmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhhmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((192061/500000),(298083/500000)), ((75499/500000),(201211/500000)), ((103/160),(880703/1000000)), ((638401/1000000),(907/1000)), ((103/160),(880703/1000000)), ((196989/250000),(1)), ((220539/1000000),(533817/1000000)), ((129217/1000000),(170641/500000)), ((4369/8000),(787703/1000000)), ((266041/1000000),(28533/50000)), ((70551/200000),(270413/500000)), ((736401/1000000),(437097/500000)), ((405953/500000),(1)), ((127439/1000000),(453611/1000000))]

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
   Bracket.fact (0,2,6) false, Bracket.fact (1,4,6) true, Bracket.fact (1,3,6) true,
   Bracket.fact (0,4,6) false, Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true, Bracket.fact (0,3,6) false,
   Bracket.fact (0,6,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true,
   Bracket.fact (3,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (5,6,9) true,
   Bracket.fact (6,8,9) false, Bracket.fact (1,7,9) false, Bracket.fact (0,6,9) true,
   Bracket.fact (1,5,6) false, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true,
   Bracket.fact (4,6,7) true, Bracket.fact (6,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(232152430097/1000000000000)⟩, ⟨areaIndex (3,5,8),false,(46158557/200000000)⟩, ⟨areaIndex (2,8,9),false,(88686029089/200000000000)⟩,
   ⟨areaIndex (2,5,9),false,(103721933/160000000)⟩, ⟨areaIndex (2,4,8),false,(131987/250000)⟩, ⟨areaIndex (2,4,5),false,(880703/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(150421/160000)⟩, ⟨areaIndex (1,8,9),false,(143296148813/200000000000)⟩, ⟨areaIndex (1,5,9),false,(458748176889/500000000000)⟩,
   ⟨areaIndex (1,4,5),false,(880703/1000000)⟩, ⟨areaIndex (1,3,9),false,(330924424061/500000000000)⟩, ⟨areaIndex (1,3,5),false,(492978593/500000000)⟩,
   ⟨areaIndex (1,2,8),false,(63790373277/100000000000)⟩, ⟨areaIndex (1,2,5),false,(145941/200000)⟩, ⟨areaIndex (1,2,4),false,(145941/200000)⟩,
   ⟨areaIndex (1,2,3),false,(132368487/200000000)⟩, ⟨areaIndex (0,5,9),false,(307939/500000)⟩, ⟨areaIndex (0,4,9),false,(841939488149/1000000000000)⟩,
   ⟨areaIndex (0,4,5),false,(271202801117/500000000000)⟩, ⟨areaIndex (0,3,9),false,(779561/1000000)⟩, ⟨areaIndex (0,3,5),false,(307939/500000)⟩,
   ⟨areaIndex (0,2,9),false,(16140679/32000000)⟩, ⟨areaIndex (0,2,4),false,(880703/1000000)⟩, ⟨areaIndex (0,2,3),false,(434959218151/500000000000)⟩,
   ⟨areaIndex (0,1,9),false,(57464048011/100000000000)⟩, ⟨areaIndex (0,1,7),false,(46575039171/100000000000)⟩, ⟨areaIndex (0,1,5),false,(61960714129/250000000000)⟩,
   ⟨areaIndex (0,1,4),false,(343778435323/500000000000)⟩, ⟨areaIndex (0,1,2),false,(43502531103/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (4,5,9),true,(56278067/160000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,6),true,(55421739623/500000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(120602569903/1000000000000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(119297/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(123338481611/500000000000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(135815962901/500000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(72777177779/100000000000)⟩, ⟨areaIndex (1,3,4),true,(163777133/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(83793051/800000000)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(209822514427/500000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(21507724567/125000000000)⟩, ⟨areaIndex (0,4,6),true,(81701684121/500000000000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(15028840929/50000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(103/160)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(23586797569/125000000000)⟩, ⟨areaIndex (0,1,7),true,(279/1000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(211258810221/500000000000)⟩,
   ⟨areaIndex (0,1,2),true,(279/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,8) true false
      [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10])] (232152430097/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,8) true false
      [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10])] (46158557/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (88686029089/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (103721933/160000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (131987/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (880703/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (150421/160000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (143296148813/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (458748176889/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (880703/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (330924424061/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (492978593/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (63790373277/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (145941/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (145941/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (132368487/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (307939/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (841939488149/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (271202801117/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (779561/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (307939/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (16140679/32000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (880703/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (434959218151/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (57464048011/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (46575039171/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (61960714129/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (343778435323/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (43502531103/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (56278067/160000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,6) true true
      [((-1),[4, 7]), ((1),[3, 4]), ((1),[7]), ((1),[6]), ((-1),[]), ((-1),[3, 6])] (55421739623/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (120602569903/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (119297/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (123338481611/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (135815962901/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (72777177779/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (163777133/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (83793051/800000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (209822514427/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (21507724567/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,6) false true
      [((1),[4, 7]), ((-1),[0, 4]), ((-1),[6]), ((1),[0, 6])] (81701684121/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (15028840929/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (103/160) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (23586797569/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (211258810221/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,4) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,4,5) 6

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,3,4,5,6⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,3,4,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨1,4,5,6,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,0,1,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨8,1,2,5,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,1,2,5,8⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 2 1 3 4 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 4 3 5 7 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 4 3 5 8 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 0 6 1 2 4 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 6 1 2 5 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 1 2 0 5 7 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 1 3 0 5 7 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 1 3 0 7 8 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 1 3 5 6 7 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 1 5 0 3 4 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 1 9 0 2 5 6

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 2 4 0 1 3 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 2 5 3 4 6 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 2 6 0 1 5 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 3 5 0 1 4 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 5 9 2 4 7 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (0,1,4,6)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,1,6,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (0,3,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,5,7,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,7,8,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (1,2,4,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,2,5,6)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,3,7,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,5,6,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,4,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (2,5,7,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (3,5,7,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (3,5,8,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (4,6,7,9)

def clause46 : Clause := [(relation46.index facts false).getD []]

def terms47 : SignedPoly := [((1),[(0,1,4),(0,1,7)]), ((-1023/1000),[(0,1,4)]), ((-1023/1000),[(0,4,7)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 4) (c := 3) (d := 7) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms48 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms49 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(1,6,7)]), ((1),[(6,7,9)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation51 : Relation := .fan (0,1,7) 6

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (0,1,9) 6

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (0,4,9) 7

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (0,8,9) 7

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (1,2,4) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (1,5,7) 6

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (2,4,6) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (2,4,8) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (2,5,9) 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .fan (3,5,7) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (3,5,9) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (4,5,7) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨1,0,2,6,7⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨1,5,6,7,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 0 7 1 2 8 9

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 1 7 2 3 4 5

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 3 5 0 4 8 9

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 5 9 0 1 3 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (0,1,2,6)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (0,4,7,9)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (4,5,8,9)

def clause72 : Clause := [(relation72.index facts false).getD []]

def terms73 : SignedPoly := [((-1),[(2,4,8),(2,8,9)]), ((-1023/1000),[(2,4,8)]), ((1023/1000),[(4,8,9)])]

def clause73 : Clause := [(terms73.index facts).getD []]

theorem clause73_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause73).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms73 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms73,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation74 : Relation := .fan (0,1,2) 6

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .fan (1,2,5) 6

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (4,5,9) 8

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 2 5 1 3 4 7

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 4 8 2 3 5 9

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .fan (3,6,9) 7

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .fan (1,3,9) 7

def clause82 : Clause := [(relation82.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   clause73_holds S hs,
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[90, 82, 64],⟨areaIndex (0,1,4),true,(349403/1000000)⟩⟩, .regular ⟨.polynomial 1,[78, 76, 33],⟨areaIndex (0,5,9),true,(290741/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[18, 77, 34],⟨areaIndex (0,5,7),false,(214939/500000)⟩⟩, .regular ⟨.polynomial 2,[12, 67, 66],⟨areaIndex (4,5,6),false,(694703/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[97, 87, 95, 90, 31],⟨areaIndex (0,2,5),true,(6259/31250)⟩⟩, .regular ⟨.polynomial 4,[96, 86, 94, 88, 32],⟨areaIndex (0,5,7),true,(136487/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[99, 67, 97, 77, 30],⟨areaIndex (1,2,5),true,(176001/500000)⟩⟩, .regular ⟨.polynomial 6,[77, 70, 76, 71, 16],⟨areaIndex (1,3,6),true,(18829/200000)⟩⟩,
   .regular ⟨.polynomial 7,[78, 69, 74, 73, 19],⟨areaIndex (1,4,9),true,(311663/1000000)⟩⟩, .regular ⟨.polynomial 8,[73, 70, 0, 72, 18],⟨areaIndex (1,6,9),true,(21239/200000)⟩⟩,
   .regular ⟨.polynomial 9,[103, 57, 94, 81, 22],⟨areaIndex (0,2,9),true,(165847/1000000)⟩⟩, .regular ⟨.polynomial 9,[104, 58, 95, 82, 32],⟨areaIndex (1,2,8),true,(41949/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(41949/200000)⟩, ⟨areaIndex (0,2,9),true,(165847/1000000)⟩, ⟨areaIndex (1,6,9),true,(21239/200000)⟩,
   ⟨areaIndex (1,4,9),true,(311663/1000000)⟩, ⟨areaIndex (1,3,6),true,(18829/200000)⟩, ⟨areaIndex (1,2,5),true,(176001/500000)⟩,
   ⟨areaIndex (0,5,7),true,(136487/1000000)⟩, ⟨areaIndex (0,2,5),true,(6259/31250)⟩, ⟨areaIndex (4,5,6),false,(694703/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(214939/500000)⟩, ⟨areaIndex (0,5,9),true,(290741/1000000)⟩, ⟨areaIndex (0,1,4),true,(349403/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[98, 61, 96, 65, 16],⟨areaIndex (0,2,7),true,(83173/500000)⟩⟩, .regular ⟨.polynomial 11,[67, 62, 66, 64, 17],⟨areaIndex (2,5,7),true,(28699/200000)⟩⟩,
   .regular ⟨.polynomial 12,[100, 57, 94, 73, 18],⟨areaIndex (0,3,4),true,(134413/1000000)⟩⟩, .regular ⟨.polynomial 13,[3, 46, 77, 62, 22],⟨areaIndex (2,5,8),true,(123281/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[103, 48, 91, 77, 32],⟨areaIndex (1,7,9),true,(73463/500000)⟩⟩, .regular ⟨.polynomial 15,[96, 49, 92, 52, 33],⟨areaIndex (4,7,9),true,(116481/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[89, 49, 79, 65, 25],⟨areaIndex (2,5,9),true,(282317/1000000)⟩⟩, .regular ⟨.polynomial 17,[89, 6, 63, 112, 87, 105, 42],⟨areaIndex (1,4,7),true,(25993/200000)⟩⟩,
   .regular ⟨.polynomial 18,[61, 100, 53, 5, 60, 101, 38],⟨areaIndex (3,7,8),true,(3137/31250)⟩⟩, .regular ⟨.polynomial 19,[61, 100, 52, 6, 60, 101, 39],⟨areaIndex (3,8,9),true,(71417/500000)⟩⟩,
   .regular ⟨.polynomial 20,[95, 100, 76, 112, 87, 107, 35],⟨areaIndex (0,4,6),true,(212457/1000000)⟩⟩, .regular ⟨.polynomial 21,[4, 113, 84, 108, 94, 101, 36],⟨areaIndex (0,6,9),true,(136283/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(136283/1000000)⟩, ⟨areaIndex (0,4,6),true,(212457/1000000)⟩, ⟨areaIndex (3,8,9),true,(71417/500000)⟩,
   ⟨areaIndex (3,7,8),true,(3137/31250)⟩, ⟨areaIndex (1,4,7),true,(25993/200000)⟩, ⟨areaIndex (2,5,9),true,(282317/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(116481/1000000)⟩, ⟨areaIndex (1,7,9),true,(73463/500000)⟩, ⟨areaIndex (2,5,8),true,(123281/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(134413/1000000)⟩, ⟨areaIndex (2,5,7),true,(28699/200000)⟩, ⟨areaIndex (0,2,7),true,(83173/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[18, 95, 56, 117, 99, 17, 40],⟨areaIndex (1,2,7),true,(115893/1000000)⟩⟩, .regular ⟨.polynomial 23,[57, 117, 100, 94, 23, 93, 35],⟨areaIndex (0,5,7),true,(202487/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[55, 118, 100, 94, 101, 93, 36],⟨areaIndex (0,7,8),true,(68371/500000)⟩⟩, .regular ⟨.polynomial 25,[57, 96, 59, 19, 61, 95, 37],⟨areaIndex (5,6,7),true,(30939/200000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 90, 71, 119, 108, 97, 37],⟨areaIndex (0,3,8),true,(124319/1000000)⟩⟩, .regular ⟨.polynomial 27,[24, 19, 107, 100, 114, 90, 53],⟨areaIndex (2,5,6),true,(82191/500000)⟩⟩,
   .regular ⟨.polynomial 28,[122, 83, 98, 116, 119, 89, 44],⟨areaIndex (0,3,7),true,(181507/1000000)⟩⟩, .regular ⟨.polynomial 29,[76, 17, 69, 85, 75, 1, 37],⟨areaIndex (4,6,7),true,(101831/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[123, 82, 93, 117, 30, 104, 56],⟨areaIndex (2,5,6),true,(174421/1000000)⟩⟩, .regular ⟨.polynomial 31,[32, 73, 113, 102, 121, 79, 53],⟨areaIndex (1,4,8),true,(191151/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[87, 65, 83, 69, 86, 66, 37],⟨areaIndex (4,7,8),true,(103827/1000000)⟩⟩, .regular ⟨.polynomial 33,[125, 12, 99],⟨areaIndex (0,1,4),true,(398457/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(398457/1000000)⟩, ⟨areaIndex (4,7,8),true,(103827/1000000)⟩, ⟨areaIndex (1,4,8),true,(191151/1000000)⟩,
   ⟨areaIndex (2,5,6),true,(174421/1000000)⟩, ⟨areaIndex (4,6,7),true,(101831/1000000)⟩, ⟨areaIndex (0,3,7),true,(181507/1000000)⟩,
   ⟨areaIndex (2,5,6),true,(82191/500000)⟩, ⟨areaIndex (0,3,8),true,(124319/1000000)⟩, ⟨areaIndex (5,6,7),true,(30939/200000)⟩,
   ⟨areaIndex (0,7,8),true,(68371/500000)⟩, ⟨areaIndex (0,5,7),true,(202487/1000000)⟩, ⟨areaIndex (1,2,7),true,(115893/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[126, 12, 26],⟨areaIndex (0,1,9),true,(167739/500000)⟩⟩, .regular ⟨.polynomial 35,[6, 112, 74],⟨areaIndex (0,3,9),true,(367507/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 113, 70],⟨areaIndex (0,5,9),true,(388487/1000000)⟩⟩, .regular ⟨.polynomial 37,[12, 114, 68],⟨areaIndex (0,8,9),true,(161371/500000)⟩⟩,
   .regular ⟨.polynomial 38,[15, 20, 93],⟨areaIndex (1,2,4),true,(169429/500000)⟩⟩, .regular ⟨.polynomial 39,[113, 104, 8],⟨areaIndex (1,2,5),true,(360421/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[110, 25, 79],⟨areaIndex (1,3,9),true,(166463/500000)⟩⟩, .regular ⟨.polynomial 41,[106, 103, 15],⟨areaIndex (1,5,7),true,(68139/200000)⟩⟩,
   .regular ⟨.polynomial 42,[97, 93, 9],⟨areaIndex (2,4,8),true,(289827/1000000)⟩⟩, .regular ⟨.polynomial 43,[31, 93, 77],⟨areaIndex (2,5,9),true,(65899/200000)⟩⟩,
   .regular ⟨.polynomial 44,[86, 25, 79],⟨areaIndex (3,5,7),true,(17899/62500)⟩⟩, .regular ⟨.polynomial 45,[87, 25, 78],⟨areaIndex (3,5,9),true,(164417/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(164417/500000)⟩, ⟨areaIndex (3,5,7),true,(17899/62500)⟩, ⟨areaIndex (2,5,9),true,(65899/200000)⟩,
   ⟨areaIndex (2,4,8),true,(289827/1000000)⟩, ⟨areaIndex (1,5,7),true,(68139/200000)⟩, ⟨areaIndex (1,3,9),true,(166463/500000)⟩,
   ⟨areaIndex (1,2,5),true,(360421/1000000)⟩, ⟨areaIndex (1,2,4),true,(169429/500000)⟩, ⟨areaIndex (0,8,9),true,(161371/500000)⟩,
   ⟨areaIndex (0,5,9),true,(388487/1000000)⟩, ⟨areaIndex (0,3,9),true,(367507/1000000)⟩, ⟨areaIndex (0,1,9),true,(167739/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[16, 30, 78],⟨areaIndex (4,6,9),true,(19457/62500)⟩⟩, .support 47 ⟨areaIndex (0,1,4), areaIndex (0,1,7), areaIndex (0,4,7), (1023/1000)⟩ [13, 74] ⟨areaIndex (0,4,7),true,(217047/1000000)⟩,
   .support 48 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [97, 54] ⟨areaIndex (2,4,9),true,(67507/500000)⟩, .regular ⟨.polynomial 49,[97],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,0,4, true⟩,[80, 124, 137, 142, 16, 138],⟨areaIndex (0,4,6),true,(222803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,2,3, true⟩,[81, 125, 138, 143, 76, 68],⟨areaIndex (2,3,6),false,(127893/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,2,4, true⟩,[82, 126, 139, 144, 76, 68],⟨areaIndex (2,4,6),false,(330073/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,3,4, false⟩,[83, 127, 140, 145, 40, 125, 114],⟨areaIndex (3,4,6),true,(132037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,4,5, false⟩,[84, 128, 141, 146, 139, 121, 110],⟨areaIndex (4,5,6),true,(456437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,4,8, false⟩,[85, 129, 142, 147, 137, 23, 12],⟨areaIndex (4,6,8),true,(7803/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[86, 130, 143, 148, 32, 14, 44],⟨areaIndex (5,6,7),true,(198263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,8, true⟩,[87, 131, 144, 149, 135, 121, 43],⟨areaIndex (5,6,8),true,(66163/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(66163/500000)⟩, ⟨areaIndex (5,6,7),true,(198263/1000000)⟩, ⟨areaIndex (4,6,8),true,(7803/50000)⟩,
   ⟨areaIndex (4,5,6),true,(456437/1000000)⟩, ⟨areaIndex (3,4,6),true,(132037/1000000)⟩, ⟨areaIndex (2,4,6),false,(330073/500000)⟩,
   ⟨areaIndex (2,3,6),false,(127893/200000)⟩, ⟨areaIndex (0,4,6),true,(222803/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,4,9),true,(67507/500000)⟩, ⟨areaIndex (0,4,7),true,(217047/1000000)⟩, ⟨areaIndex (4,6,9),true,(19457/62500)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,5,9, true⟩,[88, 132, 145, 150, 21, 121, 14],⟨areaIndex (5,6,9),true,(42003/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[89, 133, 146, 151, 136, 44, 109],⟨areaIndex (6,7,9),true,(6533/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 6,2,9, false⟩,[89, 126, 9, 152, 51, 133, 11],⟨areaIndex (2,6,9),true,(13567/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[85, 116, 13, 50, 25, 118, 105],⟨areaIndex (3,7,9),true,(121987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,2,6, true⟩,[83, 0, 139, 33, 149, 121, 1],⟨areaIndex (2,6,7),true,(59403/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[83, 101, 141, 145, 158, 24, 23],⟨areaIndex (1,2,8),true,(303223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[84, 102, 142, 146, 155, 46, 22],⟨areaIndex (1,7,8),true,(191649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[85, 103, 143, 147, 29, 109, 19],⟨areaIndex (3,8,9),true,(90251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,0,1, true⟩,[84, 100, 143, 42, 94, 92],⟨areaIndex (0,1,7),false,(10963/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[85, 101, 144, 43, 162, 27, 140],⟨areaIndex (1,2,7),true,(40367/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[86, 102, 145, 44, 161, 78],⟨areaIndex (1,5,7),false,(313181/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[87, 103, 146, 45, 34, 132],⟨areaIndex (1,7,9),true,(31091/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(31091/200000)⟩, ⟨areaIndex (1,5,7),false,(313181/500000)⟩, ⟨areaIndex (1,2,7),true,(40367/250000)⟩,
   ⟨areaIndex (0,1,7),false,(10963/25000)⟩, ⟨areaIndex (3,8,9),true,(90251/500000)⟩, ⟨areaIndex (1,7,8),true,(191649/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(303223/1000000)⟩, ⟨areaIndex (2,6,7),true,(59403/500000)⟩, ⟨areaIndex (3,7,9),true,(121987/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(13567/125000)⟩, ⟨areaIndex (6,7,9),true,(6533/62500)⟩, ⟨areaIndex (5,6,9),true,(42003/100000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[88, 104, 147, 46, 57, 118, 114],⟨areaIndex (3,4,7),true,(99253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[88, 129, 141, 3, 37, 159, 58],⟨areaIndex (0,4,7),true,(121543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[88, 127, 54, 4, 31, 129, 116],⟨areaIndex (3,7,9),true,(61789/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[85, 0, 3, 143, 163, 46, 35],⟨areaIndex (0,7,8),true,(8211/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[86, 1, 4, 144, 140, 20, 27],⟨areaIndex (4,6,7),true,(26569/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[86, 20, 140, 141, 145, 4, 30],⟨areaIndex (3,6,7),true,(114081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[7, 19, 138, 141, 139, 6],⟨areaIndex (1,6,9),true,(31531/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[8, 20, 139, 142, 150, 33, 127],⟨areaIndex (2,6,9),true,(128113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[87, 109, 8, 13, 150, 123, 122],⟨areaIndex (3,4,7),true,(51093/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[27, 3, 16, 137, 36, 124, 23],⟨areaIndex (4,7,8),true,(27457/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,6, false⟩,[87, 118, 66, 37, 167, 29, 160],⟨areaIndex (0,6,8),true,(111169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,6, false⟩,[87, 1, 132, 136, 168, 30, 0],⟨areaIndex (0,6,7),true,(23813/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(23813/200000)⟩, ⟨areaIndex (0,6,8),true,(111169/1000000)⟩, ⟨areaIndex (4,7,8),true,(27457/200000)⟩,
   ⟨areaIndex (3,4,7),true,(51093/500000)⟩, ⟨areaIndex (2,6,9),true,(128113/1000000)⟩, ⟨areaIndex (1,6,9),true,(31531/250000)⟩,
   ⟨areaIndex (3,6,7),true,(114081/1000000)⟩, ⟨areaIndex (4,6,7),true,(26569/200000)⟩, ⟨areaIndex (0,7,8),true,(8211/50000)⟩,
   ⟨areaIndex (3,7,9),true,(61789/500000)⟩, ⟨areaIndex (0,4,7),true,(121543/500000)⟩, ⟨areaIndex (3,4,7),true,(99253/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[88, 2, 133, 137, 138, 68],⟨areaIndex (2,5,7),true,(143967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[89, 3, 134, 138, 33, 131, 86],⟨areaIndex (3,5,7),false,(61173/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[90, 4, 135, 139, 91, 86],⟨areaIndex (4,5,7),false,(15283/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,6, false⟩,[89, 116, 135, 136, 54, 27, 26],⟨areaIndex (5,6,7),true,(100747/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[84, 28, 30, 124, 7, 41, 10],⟨areaIndex (3,7,8),true,(145157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,6, false⟩,[2, 122, 7, 125, 36, 167, 5],⟨areaIndex (0,6,8),true,(14589/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[3, 123, 8, 126, 144, 5],⟨areaIndex (2,5,8),true,(127479/1000000)⟩⟩, .regular ⟨.polynomial 50,[151, 29],⟨areaIndex (1,5,9),true,(352189/500000)⟩⟩,
   .regular ⟨.polynomial 51,[182, 8, 152],⟨areaIndex (0,1,7),true,(61013/200000)⟩⟩, .regular ⟨.polynomial 52,[183, 69, 14],⟨areaIndex (0,1,9),true,(355407/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[20, 169, 76],⟨areaIndex (0,4,9),true,(452567/1000000)⟩⟩, .regular ⟨.polynomial 54,[19, 170, 124],⟨areaIndex (0,8,9),true,(17511/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(17511/50000)⟩, ⟨areaIndex (0,4,9),true,(452567/1000000)⟩, ⟨areaIndex (0,1,9),true,(355407/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(61013/200000)⟩, ⟨areaIndex (1,5,9),true,(352189/500000)⟩, ⟨areaIndex (2,5,8),true,(127479/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(14589/125000)⟩, ⟨areaIndex (3,7,8),true,(145157/1000000)⟩, ⟨areaIndex (5,6,7),true,(100747/500000)⟩,
   ⟨areaIndex (4,5,7),false,(15283/25000)⟩, ⟨areaIndex (3,5,7),false,(61173/100000)⟩, ⟨areaIndex (2,5,7),true,(143967/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 55,[26, 76, 149],⟨areaIndex (1,2,4),true,(384433/1000000)⟩⟩, .regular ⟨.polynomial 56,[160, 157, 9],⟨areaIndex (1,5,7),true,(193747/500000)⟩⟩,
   .regular ⟨.polynomial 57,[151, 33, 21],⟨areaIndex (2,4,6),true,(344651/1000000)⟩⟩, .regular ⟨.polynomial 58,[152, 148, 17],⟨areaIndex (2,4,8),true,(64657/200000)⟩⟩,
   .regular ⟨.polynomial 59,[15, 148, 132],⟨areaIndex (2,5,9),true,(329967/1000000)⟩⟩, .regular ⟨.polynomial 60,[141, 12, 134],⟨areaIndex (3,5,7),true,(331157/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[142, 34, 133],⟨areaIndex (3,5,9),true,(183251/500000)⟩⟩, .regular ⟨.polynomial 62,[139, 21, 136],⟨areaIndex (4,5,7),true,(64657/200000)⟩⟩,
   .regular ⟨.polynomial 63,[197, 164, 194, 34, 35],⟨areaIndex (1,2,6),true,(93413/1000000)⟩⟩, .regular ⟨.polynomial 64,[168, 33, 13, 165, 34],⟨areaIndex (1,6,9),true,(7979/62500)⟩⟩,
   .regular ⟨.polynomial 11,[160, 155, 159, 15, 110],⟨areaIndex (2,5,7),true,(72353/500000)⟩⟩, .regular ⟨.polynomial 65,[33, 139, 182, 3, 104],⟨areaIndex (4,7,9),true,(3829/31250)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(3829/31250)⟩, ⟨areaIndex (2,5,7),true,(72353/500000)⟩, ⟨areaIndex (1,6,9),true,(7979/62500)⟩,
   ⟨areaIndex (1,2,6),true,(93413/1000000)⟩, ⟨areaIndex (4,5,7),true,(64657/200000)⟩, ⟨areaIndex (3,5,9),true,(183251/500000)⟩,
   ⟨areaIndex (3,5,7),true,(331157/1000000)⟩, ⟨areaIndex (2,5,9),true,(329967/1000000)⟩, ⟨areaIndex (2,4,8),true,(64657/200000)⟩,
   ⟨areaIndex (2,4,6),true,(344651/1000000)⟩, ⟨areaIndex (1,5,7),true,(193747/500000)⟩, ⟨areaIndex (1,2,4),true,(384433/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 13,[42, 139, 170, 155, 115],⟨areaIndex (2,5,8),true,(27083/200000)⟩⟩, .regular ⟨.polynomial 14,[15, 141, 184, 17, 125],⟨areaIndex (1,7,9),true,(160031/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 188, 164, 200, 175, 195, 123],⟨areaIndex (0,4,6),true,(112947/500000)⟩⟩, .regular ⟨.polynomial 21,[10, 201, 19, 196, 182, 189, 124],⟨areaIndex (0,6,9),true,(71839/500000)⟩⟩,
   .regular ⟨.polynomial 66,[46, 187, 159, 19, 183, 36, 119],⟨areaIndex (0,2,7),true,(179467/1000000)⟩⟩, .regular ⟨.polynomial 23,[145, 205, 188, 182, 74, 181, 123],⟨areaIndex (0,5,7),true,(216221/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[173, 16, 160, 44, 168, 182, 62],⟨areaIndex (1,4,7),true,(69341/500000)⟩⟩, .regular ⟨.polynomial 30,[206, 35, 23, 200, 76, 10, 139],⟨areaIndex (2,5,6),true,(98941/500000)⟩⟩,
   .regular ⟨.polynomial 68,[196, 13, 20, 162, 21, 156, 136],⟨areaIndex (4,8,9),true,(176567/1000000)⟩⟩, .regular ⟨.polynomial 69,[209, 149, 185, 78, 24, 14, 125],⟨areaIndex (0,3,7),true,(102033/500000)⟩⟩,
   .regular ⟨.polynomial 70,[208, 203, 13],⟨areaIndex (0,1,2),true,(279413/1000000)⟩⟩, .regular ⟨.polynomial 33,[209, 8, 183],⟨areaIndex (0,1,4),true,(205947/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(205947/500000)⟩, ⟨areaIndex (0,1,2),true,(279413/1000000)⟩, ⟨areaIndex (0,3,7),true,(102033/500000)⟩,
   ⟨areaIndex (4,8,9),true,(176567/1000000)⟩, ⟨areaIndex (2,5,6),true,(98941/500000)⟩, ⟨areaIndex (1,4,7),true,(69341/500000)⟩,
   ⟨areaIndex (0,5,7),true,(216221/1000000)⟩, ⟨areaIndex (0,2,7),true,(179467/1000000)⟩, ⟨areaIndex (0,6,9),true,(71839/500000)⟩,
   ⟨areaIndex (0,4,6),true,(112947/500000)⟩, ⟨areaIndex (1,7,9),true,(160031/1000000)⟩, ⟨areaIndex (2,5,8),true,(27083/200000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 34,[210, 8, 14],⟨areaIndex (0,1,9),true,(182171/500000)⟩⟩, .regular ⟨.polynomial 35,[3, 196, 46],⟨areaIndex (0,3,9),true,(105161/250000)⟩⟩,
   .regular ⟨.polynomial 71,[48, 197, 14],⟨areaIndex (0,4,9),true,(229307/500000)⟩⟩, .regular ⟨.polynomial 36,[9, 198, 155],⟨areaIndex (0,5,9),true,(402221/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[54, 9, 177],⟨areaIndex (1,2,4),true,(7863/20000)⟩⟩, .regular ⟨.polynomial 39,[20, 188, 9],⟨areaIndex (1,2,5),true,(76859/200000)⟩⟩,
   .regular ⟨.polynomial 40,[194, 16, 51],⟨areaIndex (1,3,9),true,(376609/1000000)⟩⟩, .regular ⟨.polynomial 43,[20, 175, 159],⟨areaIndex (2,5,9),true,(165353/500000)⟩⟩,
   .regular ⟨.polynomial 72,[164, 11, 159],⟨areaIndex (4,5,9),true,(362567/1000000)⟩⟩, .regular ⟨.polynomial 46,[52, 21, 67],⟨areaIndex (4,6,9),true,(359901/1000000)⟩⟩,
   .support 73 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [30, 132] ⟨areaIndex (4,8,9),true,(183153/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,3,4, false⟩,[159, 26, 216, 221, 116, 201, 190],⟨areaIndex (3,4,6),true,(132051/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(132051/1000000)⟩, ⟨areaIndex (4,8,9),true,(183153/1000000)⟩, ⟨areaIndex (4,6,9),true,(359901/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(362567/1000000)⟩, ⟨areaIndex (2,5,9),true,(165353/500000)⟩, ⟨areaIndex (1,3,9),true,(376609/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(76859/200000)⟩, ⟨areaIndex (1,2,4),true,(7863/20000)⟩, ⟨areaIndex (0,5,9),true,(402221/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(229307/500000)⟩, ⟨areaIndex (0,3,9),true,(105161/250000)⟩, ⟨areaIndex (0,1,9),true,(182171/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[160, 27, 217, 222, 18, 34, 25],⟨areaIndex (5,6,7),true,(42393/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[161, 28, 218, 223, 208, 23, 181],⟨areaIndex (6,7,9),true,(107329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[65, 194, 50, 224, 15, 64],⟨areaIndex (1,2,6),true,(187/2000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[158, 191, 17, 22, 215, 35, 178],⟨areaIndex (4,7,8),true,(7351/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[154, 172, 212, 216, 17, 11, 10],⟨areaIndex (1,2,8),true,(316897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[155, 173, 213, 217, 19, 56, 35],⟨areaIndex (3,7,8),true,(158913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[156, 174, 214, 218, 16, 180, 35],⟨areaIndex (3,8,9),true,(196071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,6, true⟩,[156, 31, 214, 65, 224, 40, 59],⟨areaIndex (2,6,7),true,(26187/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[156, 172, 215, 26, 21, 14, 211],⟨areaIndex (1,2,7),true,(33027/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[157, 173, 216, 27, 20, 49],⟨areaIndex (1,7,9),true,(8069/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[158, 174, 217, 28, 19, 13],⟨areaIndex (4,7,9),true,(124001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[158, 199, 211, 2, 23, 229, 128],⟨areaIndex (0,4,7),true,(122487/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(122487/500000)⟩, ⟨areaIndex (4,7,9),true,(124001/1000000)⟩, ⟨areaIndex (1,7,9),true,(8069/50000)⟩,
   ⟨areaIndex (1,2,7),true,(33027/200000)⟩, ⟨areaIndex (2,6,7),true,(26187/200000)⟩, ⟨areaIndex (3,8,9),true,(196071/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(158913/1000000)⟩, ⟨areaIndex (1,2,8),true,(316897/1000000)⟩, ⟨areaIndex (4,7,8),true,(7351/50000)⟩,
   ⟨areaIndex (1,2,6),true,(187/2000)⟩, ⟨areaIndex (6,7,9),true,(107329/1000000)⟩, ⟨areaIndex (5,6,7),true,(42393/200000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[158, 197, 29, 3, 17, 199, 186],⟨areaIndex (3,7,9),true,(25829/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[155, 0, 3, 213, 233, 116, 49],⟨areaIndex (0,7,8),true,(168623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[156, 1, 4, 214, 210, 14, 16],⟨areaIndex (4,6,7),true,(5601/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[76, 14, 207, 210, 55, 5],⟨areaIndex (1,6,9),true,(4017/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[77, 15, 208, 211, 219, 20, 196],⟨areaIndex (2,6,9),true,(128293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,6, false⟩,[153, 13, 198, 202, 234, 38, 59],⟨areaIndex (0,6,7),true,(60293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[154, 14, 199, 203, 204, 41],⟨areaIndex (2,5,7),true,(18263/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,6, false⟩,[64, 184, 15, 187, 40, 229, 1],⟨areaIndex (0,6,8),true,(117413/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[212, 18],⟨areaIndex (1,5,9),true,(707179/1000000)⟩⟩, .regular ⟨.polynomial 74,[243, 238, 18],⟨areaIndex (0,1,2),true,(559/2000)⟩⟩,
   .regular ⟨.polynomial 51,[244, 4, 214],⟨areaIndex (0,1,7),true,(153293/500000)⟩⟩, .regular ⟨.polynomial 52,[245, 43, 7],⟨areaIndex (0,1,9),true,(182611/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(182611/500000)⟩, ⟨areaIndex (0,1,7),true,(153293/500000)⟩, ⟨areaIndex (0,1,2),true,(559/2000)⟩,
   ⟨areaIndex (1,5,9),true,(707179/1000000)⟩, ⟨areaIndex (0,6,8),true,(117413/1000000)⟩, ⟨areaIndex (2,5,7),true,(18263/125000)⟩,
   ⟨areaIndex (0,6,7),true,(60293/500000)⟩, ⟨areaIndex (2,6,9),true,(128293/1000000)⟩, ⟨areaIndex (1,6,9),true,(4017/31250)⟩,
   ⟨areaIndex (4,6,7),true,(5601/40000)⟩, ⟨areaIndex (0,7,8),true,(168623/1000000)⟩, ⟨areaIndex (3,7,9),true,(25829/200000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 53,[12, 231, 13],⟨areaIndex (0,4,9),true,(18479/40000)⟩⟩, .regular ⟨.polynomial 54,[11, 232, 186],⟨areaIndex (0,8,9),true,(354623/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[17, 43, 211],⟨areaIndex (1,2,4),true,(396817/1000000)⟩⟩, .regular ⟨.polynomial 75,[24, 222, 43],⟨areaIndex (1,2,5),true,(192191/500000)⟩⟩,
   .regular ⟨.polynomial 56,[223, 220, 27],⟨areaIndex (1,5,7),true,(79593/200000)⟩⟩, .regular ⟨.polynomial 57,[214, 21, 14],⟨areaIndex (2,4,6),true,(9099/25000)⟩⟩,
   .regular ⟨.polynomial 58,[215, 211, 26],⟨areaIndex (2,4,8),true,(16651/50000)⟩⟩, .regular ⟨.polynomial 59,[12, 211, 195],⟨areaIndex (2,5,9),true,(41513/125000)⟩⟩,
   .regular ⟨.polynomial 60,[204, 26, 197],⟨areaIndex (3,5,7),true,(344913/1000000)⟩⟩, .regular ⟨.polynomial 61,[205, 26, 196],⟨areaIndex (3,5,9),true,(382071/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[202, 35, 197],⟨areaIndex (4,5,9),true,(369153/1000000)⟩⟩, .regular ⟨.polynomial 63,[13, 227, 257, 26, 98],⟨areaIndex (1,2,6),true,(11787/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(11787/125000)⟩, ⟨areaIndex (4,5,9),true,(369153/1000000)⟩, ⟨areaIndex (3,5,9),true,(382071/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(344913/1000000)⟩, ⟨areaIndex (2,5,9),true,(41513/125000)⟩, ⟨areaIndex (2,4,8),true,(16651/50000)⟩,
   ⟨areaIndex (2,4,6),true,(9099/25000)⟩, ⟨areaIndex (1,5,7),true,(79593/200000)⟩, ⟨areaIndex (1,2,5),true,(192191/500000)⟩,
   ⟨areaIndex (1,2,4),true,(396817/1000000)⟩, ⟨areaIndex (0,8,9),true,(354623/1000000)⟩, ⟨areaIndex (0,4,9),true,(18479/40000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 64,[231, 26, 15, 228, 97],⟨areaIndex (1,6,9),true,(403/3125)⟩⟩, .regular ⟨.polynomial 77,[228, 18, 227, 222, 174],⟨areaIndex (2,3,7),true,(3723/40000)⟩⟩,
   .regular ⟨.polynomial 13,[33, 201, 232, 217, 177],⟨areaIndex (2,5,8),true,(13719/100000)⟩⟩, .regular ⟨.polynomial 14,[15, 203, 246, 18, 187],⟨areaIndex (1,7,9),true,(10121/62500)⟩⟩,
   .regular ⟨.polynomial 15,[15, 204, 247, 5, 188],⟨areaIndex (4,7,9),true,(125503/1000000)⟩⟩, .regular ⟨.polynomial 20,[14, 251, 227, 263, 238, 258, 186],⟨areaIndex (0,4,6),true,(14217/62500)⟩⟩,
   .regular ⟨.polynomial 21,[10, 264, 21, 259, 245, 252, 187],⟨areaIndex (0,6,9),true,(36077/250000)⟩⟩, .regular ⟨.polynomial 66,[38, 250, 222, 20, 246, 29, 182],⟨areaIndex (0,2,7),true,(91203/500000)⟩⟩,
   .regular ⟨.polynomial 23,[208, 268, 251, 245, 52, 244, 186],⟨areaIndex (0,5,7),true,(218151/1000000)⟩⟩, .regular ⟨.polynomial 78,[247, 26, 96, 17, 245, 231, 125],⟨areaIndex (1,4,7),true,(140847/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[269, 29, 25, 263, 54, 10, 202],⟨areaIndex (2,5,6),true,(40243/200000)⟩⟩, .regular ⟨.polynomial 31,[59, 219, 259, 248, 267, 225, 199],⟨areaIndex (1,4,8),true,(200587/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(200587/1000000)⟩, ⟨areaIndex (2,5,6),true,(40243/200000)⟩, ⟨areaIndex (1,4,7),true,(140847/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(218151/1000000)⟩, ⟨areaIndex (0,2,7),true,(91203/500000)⟩, ⟨areaIndex (0,6,9),true,(36077/250000)⟩,
   ⟨areaIndex (0,4,6),true,(14217/62500)⟩, ⟨areaIndex (4,7,9),true,(125503/1000000)⟩, ⟨areaIndex (1,7,9),true,(10121/62500)⟩,
   ⟨areaIndex (2,5,8),true,(13719/100000)⟩, ⟨areaIndex (2,3,7),true,(3723/40000)⟩, ⟨areaIndex (1,6,9),true,(403/3125)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 79,[14, 17, 16, 223, 235, 216, 128],⟨areaIndex (4,8,9),true,(2873/15625)⟩⟩, .regular ⟨.polynomial 69,[273, 213, 249, 57, 26, 15, 189],⟨areaIndex (0,3,7),true,(52817/250000)⟩⟩,
   .regular ⟨.polynomial 70,[272, 267, 14],⟨areaIndex (0,1,2),true,(35037/125000)⟩⟩, .regular ⟨.polynomial 33,[273, 9, 247],⟨areaIndex (0,1,4),true,(12921/31250)⟩⟩,
   .regular ⟨.polynomial 34,[274, 9, 15],⟨areaIndex (0,1,9),true,(91567/250000)⟩⟩, .regular ⟨.polynomial 71,[41, 260, 12],⟨areaIndex (0,4,9),true,(463477/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 261, 218],⟨areaIndex (0,5,9),true,(404151/1000000)⟩⟩, .regular ⟨.polynomial 38,[46, 9, 240],⟨areaIndex (1,2,4),true,(199491/500000)⟩⟩,
   .regular ⟨.polynomial 39,[20, 251, 9],⟨areaIndex (1,2,5),true,(388511/1000000)⟩⟩, .regular ⟨.polynomial 40,[257, 17, 44],⟨areaIndex (1,3,9),true,(384081/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[226, 9, 221],⟨areaIndex (4,5,9),true,(23117/62500)⟩⟩, .regular ⟨.polynomial 46,[44, 18, 57],⟨areaIndex (4,6,9),true,(372857/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,6,9),true,(372857/1000000)⟩, ⟨areaIndex (4,5,9),true,(23117/62500)⟩, ⟨areaIndex (1,3,9),true,(384081/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(388511/1000000)⟩, ⟨areaIndex (1,2,4),true,(199491/500000)⟩, ⟨areaIndex (0,5,9),true,(404151/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(463477/1000000)⟩, ⟨areaIndex (0,1,9),true,(91567/250000)⟩, ⟨areaIndex (0,1,4),true,(12921/31250)⟩,
   ⟨areaIndex (0,1,2),true,(35037/125000)⟩, ⟨areaIndex (0,3,7),true,(52817/250000)⟩, ⟨areaIndex (4,8,9),true,(2873/15625)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.support 73 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [29, 194] ⟨areaIndex (4,8,9),true,(47167/250000)⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,3,4, false⟩,[221, 25, 278, 283, 178, 263, 252],⟨areaIndex (3,4,6),true,(66041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,4,8, false⟩,[222, 26, 279, 284, 274, 14, 31],⟨areaIndex (4,6,8),true,(167311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[223, 27, 280, 285, 18, 34, 44],⟨areaIndex (5,6,7),true,(215563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,8, true⟩,[224, 28, 281, 286, 272, 258, 25],⟨areaIndex (5,6,8),true,(1353/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[225, 29, 282, 287, 272, 25, 245],⟨areaIndex (6,7,9),true,(107737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[129, 258, 48, 288, 15, 57],⟨areaIndex (1,2,6),true,(18893/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[222, 29, 17, 23, 279, 36, 242],⟨areaIndex (4,7,8),true,(151291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[218, 236, 276, 280, 17, 12, 11],⟨areaIndex (1,2,8),true,(399/1250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,6, true⟩,[218, 28, 276, 57, 286, 39, 52],⟨areaIndex (2,6,7),true,(133199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[218, 234, 277, 25, 19, 13, 273],⟨areaIndex (1,2,7),true,(33181/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[219, 235, 278, 26, 18, 50],⟨areaIndex (1,7,9),true,(81047/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(81047/500000)⟩, ⟨areaIndex (1,2,7),true,(33181/200000)⟩, ⟨areaIndex (2,6,7),true,(133199/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(399/1250)⟩, ⟨areaIndex (4,7,8),true,(151291/1000000)⟩, ⟨areaIndex (1,2,6),true,(18893/200000)⟩,
   ⟨areaIndex (6,7,9),true,(107737/1000000)⟩, ⟨areaIndex (5,6,8),true,(1353/10000)⟩, ⟨areaIndex (5,6,7),true,(215563/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(167311/1000000)⟩, ⟨areaIndex (3,4,6),true,(66041/500000)⟩, ⟨areaIndex (4,8,9),true,(47167/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[220, 236, 279, 27, 18, 13],⟨areaIndex (4,7,9),true,(62919/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[220, 35, 273, 2, 21, 291, 190],⟨areaIndex (0,4,7),true,(245227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[220, 259, 28, 3, 16, 261, 248],⟨areaIndex (3,7,9),true,(130097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[217, 0, 3, 275, 295, 178, 49],⟨areaIndex (0,7,8),true,(84667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[218, 1, 4, 276, 272, 14, 16],⟨areaIndex (4,6,7),true,(28379/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[218, 152, 272, 273, 277, 128, 44],⟨areaIndex (3,6,7),true,(120571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[139, 14, 270, 273, 57, 6],⟨areaIndex (1,6,9),true,(64533/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[140, 15, 271, 274, 282, 47, 259],⟨areaIndex (2,6,9),true,(128501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[217, 248, 41, 49, 267, 254, 46],⟨areaIndex (3,8,9),true,(101153/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,6, false⟩,[217, 13, 262, 266, 298, 39, 61],⟨areaIndex (0,6,7),true,(30247/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[218, 14, 263, 267, 268, 43],⟨areaIndex (2,5,7),true,(146417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[211, 18, 20, 251, 134, 50, 5],⟨areaIndex (3,7,8),true,(32621/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(32621/200000)⟩, ⟨areaIndex (2,5,7),true,(146417/1000000)⟩, ⟨areaIndex (0,6,7),true,(30247/250000)⟩,
   ⟨areaIndex (3,8,9),true,(101153/500000)⟩, ⟨areaIndex (2,6,9),true,(128501/1000000)⟩, ⟨areaIndex (1,6,9),true,(64533/500000)⟩,
   ⟨areaIndex (3,6,7),true,(120571/1000000)⟩, ⟨areaIndex (4,6,7),true,(28379/200000)⟩, ⟨areaIndex (0,7,8),true,(84667/500000)⟩,
   ⟨areaIndex (3,7,9),true,(130097/1000000)⟩, ⟨areaIndex (0,4,7),true,(245227/1000000)⟩, ⟨areaIndex (4,7,9),true,(62919/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,6, false⟩,[129, 249, 16, 252, 42, 294, 2],⟨areaIndex (0,6,8),true,(23543/200000)⟩⟩, .regular ⟨.polynomial 50,[277, 19],⟨areaIndex (1,5,9),true,(707587/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[308, 303, 19],⟨areaIndex (0,1,2),true,(56093/200000)⟩⟩, .regular ⟨.polynomial 51,[309, 5, 279],⟨areaIndex (0,1,7),true,(76747/250000)⟩⟩,
   .regular ⟨.polynomial 52,[310, 45, 9],⟨areaIndex (0,1,9),true,(183187/500000)⟩⟩, .regular ⟨.polynomial 53,[15, 296, 16],⟨areaIndex (0,4,9),true,(92813/200000)⟩⟩,
   .regular ⟨.polynomial 54,[14, 297, 251],⟨areaIndex (0,8,9),true,(177667/500000)⟩⟩, .regular ⟨.polynomial 55,[20, 45, 276],⟨areaIndex (1,2,4),true,(49969/125000)⟩⟩,
   .regular ⟨.polynomial 75,[25, 287, 45],⟨areaIndex (1,2,5),true,(9717/25000)⟩⟩, .regular ⟨.polynomial 56,[288, 285, 29],⟨areaIndex (1,5,7),true,(401563/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[279, 24, 17],⟨areaIndex (2,4,6),true,(184047/500000)⟩⟩, .regular ⟨.polynomial 58,[280, 276, 27],⟨areaIndex (2,4,8),true,(337291/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(337291/1000000)⟩, ⟨areaIndex (2,4,6),true,(184047/500000)⟩, ⟨areaIndex (1,5,7),true,(401563/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(9717/25000)⟩, ⟨areaIndex (1,2,4),true,(49969/125000)⟩, ⟨areaIndex (0,8,9),true,(177667/500000)⟩,
   ⟨areaIndex (0,4,9),true,(92813/200000)⟩, ⟨areaIndex (0,1,9),true,(183187/500000)⟩, ⟨areaIndex (0,1,7),true,(76747/250000)⟩,
   ⟨areaIndex (0,1,2),true,(56093/200000)⟩, ⟨areaIndex (1,5,9),true,(707587/1000000)⟩, ⟨areaIndex (0,6,8),true,(23543/200000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 59,[13, 276, 260],⟨areaIndex (2,5,9),true,(332417/1000000)⟩⟩, .regular ⟨.polynomial 60,[269, 13, 262],⟨areaIndex (3,5,7),true,(69821/200000)⟩⟩,
   .regular ⟨.polynomial 61,[270, 17, 261],⟨areaIndex (3,5,9),true,(194153/500000)⟩⟩, .regular ⟨.polynomial 80,[21, 24, 33],⟨areaIndex (3,6,9),true,(71681/200000)⟩⟩,
   .regular ⟨.polynomial 76,[268, 39, 263],⟨areaIndex (4,5,9),true,(93667/250000)⟩⟩, .regular ⟨.polynomial 63,[14, 293, 323, 30, 164],⟨areaIndex (1,2,6),true,(11833/125000)⟩⟩,
   .regular ⟨.polynomial 64,[297, 30, 16, 294, 163],⟨areaIndex (1,6,9),true,(129127/1000000)⟩⟩, .regular ⟨.polynomial 77,[294, 20, 293, 288, 240],⟨areaIndex (2,3,7),true,(93117/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[35, 267, 298, 283, 243],⟨areaIndex (2,5,8),true,(137489/1000000)⟩⟩, .regular ⟨.polynomial 14,[16, 269, 312, 19, 253],⟨areaIndex (1,7,9),true,(40543/250000)⟩⟩,
   .regular ⟨.polynomial 15,[16, 270, 313, 5, 254],⟨areaIndex (4,7,9),true,(126651/1000000)⟩⟩, .regular ⟨.polynomial 20,[15, 317, 293, 329, 304, 324, 252],⟨areaIndex (0,4,6),true,(113923/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(113923/500000)⟩, ⟨areaIndex (4,7,9),true,(126651/1000000)⟩, ⟨areaIndex (1,7,9),true,(40543/250000)⟩,
   ⟨areaIndex (2,5,8),true,(137489/1000000)⟩, ⟨areaIndex (2,3,7),true,(93117/1000000)⟩, ⟨areaIndex (1,6,9),true,(129127/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(11833/125000)⟩, ⟨areaIndex (4,5,9),true,(93667/250000)⟩, ⟨areaIndex (3,6,9),true,(71681/200000)⟩,
   ⟨areaIndex (3,5,9),true,(194153/500000)⟩, ⟨areaIndex (3,5,7),true,(69821/200000)⟩, ⟨areaIndex (2,5,9),true,(332417/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 21,[11, 330, 22, 325, 311, 318, 253],⟨areaIndex (0,6,9),true,(144399/1000000)⟩⟩, .regular ⟨.polynomial 66,[40, 316, 288, 21, 312, 33, 248],⟨areaIndex (0,2,7),true,(91477/500000)⟩⟩,
   .regular ⟨.polynomial 23,[274, 334, 317, 311, 55, 310, 252],⟨areaIndex (0,5,7),true,(109211/500000)⟩⟩, .regular ⟨.polynomial 78,[313, 28, 162, 18, 311, 297, 191],⟨areaIndex (1,4,7),true,(35347/250000)⟩⟩,
   .regular ⟨.polynomial 30,[335, 32, 26, 329, 57, 10, 268],⟨areaIndex (2,5,6),true,(20189/100000)⟩⟩, .regular ⟨.polynomial 31,[61, 285, 325, 314, 333, 291, 265],⟨areaIndex (1,4,8),true,(8033/40000)⟩⟩,
   .regular ⟨.polynomial 69,[338, 278, 314, 59, 26, 15, 254],⟨areaIndex (0,3,7),true,(213717/1000000)⟩⟩, .regular ⟨.polynomial 70,[337, 332, 13],⟨areaIndex (0,1,2),true,(35083/125000)⟩⟩,
   .regular ⟨.polynomial 33,[338, 8, 312],⟨areaIndex (0,1,4),true,(206923/500000)⟩⟩, .regular ⟨.polynomial 34,[339, 8, 14],⟨areaIndex (0,1,9),true,(183263/500000)⟩⟩,
   .regular ⟨.polynomial 71,[44, 325, 11],⟨areaIndex (0,4,9),true,(232439/500000)⟩⟩, .regular ⟨.polynomial 36,[8, 326, 283],⟨areaIndex (0,5,9),true,(202211/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(202211/500000)⟩, ⟨areaIndex (0,4,9),true,(232439/500000)⟩, ⟨areaIndex (0,1,9),true,(183263/500000)⟩,
   ⟨areaIndex (0,1,4),true,(206923/500000)⟩, ⟨areaIndex (0,1,2),true,(35083/125000)⟩, ⟨areaIndex (0,3,7),true,(213717/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(8033/40000)⟩, ⟨areaIndex (2,5,6),true,(20189/100000)⟩, ⟨areaIndex (1,4,7),true,(35347/250000)⟩,
   ⟨areaIndex (0,5,7),true,(109211/500000)⟩, ⟨areaIndex (0,2,7),true,(91477/500000)⟩, ⟨areaIndex (0,6,9),true,(144399/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 38,[49, 8, 305],⟨areaIndex (1,2,4),true,(400293/1000000)⟩⟩, .regular ⟨.polynomial 39,[19, 316, 8],⟨areaIndex (1,2,5),true,(194777/500000)⟩⟩,
   .regular ⟨.polynomial 40,[322, 16, 47],⟨areaIndex (1,3,9),true,(385269/1000000)⟩⟩, .regular ⟨.polynomial 46,[46, 16, 57],⟨areaIndex (4,6,9),true,(376283/1000000)⟩⟩,
   .support 73 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [28, 258] ⟨areaIndex (4,8,9),true,(11943/62500)⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,3,4, false⟩,[285, 23, 342, 347, 242, 327, 316],⟨areaIndex (3,4,6),true,(26419/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,4,8, false⟩,[286, 24, 343, 348, 338, 12, 30],⟨areaIndex (4,6,8),true,(6731/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[287, 25, 344, 349, 16, 33, 44],⟨areaIndex (5,6,7),true,(21663/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[288, 26, 345, 350, 335, 22, 308],⟨areaIndex (6,7,9),true,(107787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[192, 321, 47, 351, 13, 58],⟨areaIndex (1,2,6),true,(94707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,5,8, true⟩,[193, 322, 48, 352, 338, 324, 295],⟨areaIndex (5,6,8),true,(135399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[286, 27, 16, 21, 343, 35, 306],⟨areaIndex (4,7,8),true,(19127/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(19127/125000)⟩, ⟨areaIndex (5,6,8),true,(135399/1000000)⟩, ⟨areaIndex (1,2,6),true,(94707/1000000)⟩,
   ⟨areaIndex (6,7,9),true,(107787/1000000)⟩, ⟨areaIndex (5,6,7),true,(21663/100000)⟩, ⟨areaIndex (4,6,8),true,(6731/40000)⟩,
   ⟨areaIndex (3,4,6),true,(26419/200000)⟩, ⟨areaIndex (4,8,9),true,(11943/62500)⟩, ⟨areaIndex (4,6,9),true,(376283/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(385269/1000000)⟩, ⟨areaIndex (1,2,5),true,(194777/500000)⟩, ⟨areaIndex (1,2,4),true,(400293/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[282, 300, 340, 344, 16, 11, 10],⟨areaIndex (1,2,8),true,(63969/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,6, true⟩,[282, 26, 340, 59, 350, 38, 53],⟨areaIndex (2,6,7),true,(66863/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[282, 298, 341, 23, 18, 12, 337],⟨areaIndex (1,2,7),true,(83059/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[283, 299, 342, 24, 17, 49],⟨areaIndex (1,7,9),true,(32439/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[284, 300, 343, 25, 17, 35],⟨areaIndex (4,7,9),true,(63387/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[284, 33, 337, 2, 20, 355, 254],⟨areaIndex (0,4,7),true,(245297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[284, 323, 26, 3, 15, 325, 312],⟨areaIndex (3,7,9),true,(130249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[281, 0, 3, 339, 359, 242, 48],⟨areaIndex (0,7,8),true,(21181/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[282, 1, 4, 340, 336, 14, 16],⟨areaIndex (4,6,7),true,(71193/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[282, 216, 336, 337, 341, 192, 43],⟨areaIndex (3,6,7),true,(60507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[203, 14, 334, 337, 56, 6],⟨areaIndex (1,6,9),true,(64571/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[204, 15, 335, 338, 346, 46, 323],⟨areaIndex (2,6,9),true,(128547/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(128547/1000000)⟩, ⟨areaIndex (1,6,9),true,(64571/500000)⟩, ⟨areaIndex (3,6,7),true,(60507/500000)⟩,
   ⟨areaIndex (4,6,7),true,(71193/500000)⟩, ⟨areaIndex (0,7,8),true,(21181/125000)⟩, ⟨areaIndex (3,7,9),true,(130249/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(245297/1000000)⟩, ⟨areaIndex (4,7,9),true,(63387/500000)⟩, ⟨areaIndex (1,7,9),true,(32439/200000)⟩,
   ⟨areaIndex (1,2,7),true,(83059/500000)⟩, ⟨areaIndex (2,6,7),true,(66863/500000)⟩, ⟨areaIndex (1,2,8),true,(63969/200000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[281, 312, 39, 48, 331, 318, 45],⟨areaIndex (3,8,9),true,(12881/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[222, 4, 11, 330, 332, 319, 45],⟨areaIndex (3,7,9),true,(130389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,6, false⟩,[282, 14, 327, 331, 363, 38, 61],⟨areaIndex (0,6,7),true,(121107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[283, 15, 328, 332, 333, 42],⟨areaIndex (2,5,7),true,(146469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[276, 17, 21, 316, 199, 50, 6],⟨areaIndex (3,7,8),true,(41129/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,6, false⟩,[194, 314, 17, 317, 41, 359, 2],⟨areaIndex (0,6,8),true,(11779/100000)⟩⟩,
   .regular ⟨.polynomial 50,[342, 21],⟨areaIndex (1,5,9),true,(707637/1000000)⟩⟩, .regular ⟨.polynomial 74,[373, 368, 21],⟨areaIndex (0,1,2),true,(280707/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[374, 5, 344],⟨areaIndex (0,1,7),true,(307107/1000000)⟩⟩, .regular ⟨.polynomial 52,[375, 44, 10],⟨areaIndex (0,1,9),true,(366541/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[16, 361, 17],⟨areaIndex (0,4,9),true,(465071/1000000)⟩⟩, .regular ⟨.polynomial 54,[15, 362, 316],⟨areaIndex (0,8,9),true,(44431/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(44431/125000)⟩, ⟨areaIndex (0,4,9),true,(465071/1000000)⟩, ⟨areaIndex (0,1,9),true,(366541/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(307107/1000000)⟩, ⟨areaIndex (0,1,2),true,(280707/1000000)⟩, ⟨areaIndex (1,5,9),true,(707637/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(11779/100000)⟩, ⟨areaIndex (3,7,8),true,(41129/250000)⟩, ⟨areaIndex (2,5,7),true,(146469/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(121107/1000000)⟩, ⟨areaIndex (3,7,9),true,(130389/1000000)⟩, ⟨areaIndex (3,8,9),true,(12881/62500)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 55,[21, 44, 341],⟨areaIndex (1,2,4),true,(200253/500000)⟩⟩, .regular ⟨.polynomial 75,[27, 352, 44],⟨areaIndex (1,2,5),true,(389597/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[353, 350, 30],⟨areaIndex (1,5,7),true,(40263/100000)⟩⟩, .regular ⟨.polynomial 57,[344, 25, 18],⟨areaIndex (2,4,6),true,(46139/125000)⟩⟩,
   .regular ⟨.polynomial 58,[345, 341, 28],⟨areaIndex (2,4,8),true,(42377/125000)⟩⟩, .regular ⟨.polynomial 59,[13, 341, 325],⟨areaIndex (2,5,9),true,(332469/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[334, 13, 327],⟨areaIndex (3,5,7),true,(87629/250000)⟩⟩, .regular ⟨.polynomial 61,[335, 18, 326],⟨areaIndex (3,5,9),true,(12253/31250)⟩⟩,
   .regular ⟨.polynomial 80,[22, 18, 35],⟨areaIndex (3,6,9),true,(35919/100000)⟩⟩, .regular ⟨.polynomial 76,[333, 40, 328],⟨areaIndex (4,5,9),true,(5892/15625)⟩⟩,
   .regular ⟨.polynomial 63,[14, 358, 388, 31, 229],⟨areaIndex (1,2,6),true,(94761/1000000)⟩⟩, .regular ⟨.polynomial 64,[362, 31, 16, 359, 228],⟨areaIndex (1,6,9),true,(129149/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(129149/1000000)⟩, ⟨areaIndex (1,2,6),true,(94761/1000000)⟩, ⟨areaIndex (4,5,9),true,(5892/15625)⟩,
   ⟨areaIndex (3,6,9),true,(35919/100000)⟩, ⟨areaIndex (3,5,9),true,(12253/31250)⟩, ⟨areaIndex (3,5,7),true,(87629/250000)⟩,
   ⟨areaIndex (2,5,9),true,(332469/1000000)⟩, ⟨areaIndex (2,4,8),true,(42377/125000)⟩, ⟨areaIndex (2,4,6),true,(46139/125000)⟩,
   ⟨areaIndex (1,5,7),true,(40263/100000)⟩, ⟨areaIndex (1,2,5),true,(389597/1000000)⟩, ⟨areaIndex (1,2,4),true,(200253/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 77,[359, 20, 358, 353, 305],⟨areaIndex (2,3,7),true,(23281/250000)⟩⟩, .regular ⟨.polynomial 81,[52, 8, 381, 12, 323],⟨areaIndex (1,4,8),true,(201597/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[37, 333, 364, 349, 309],⟨areaIndex (2,5,8),true,(137573/1000000)⟩⟩, .regular ⟨.polynomial 14,[17, 335, 378, 20, 319],⟨areaIndex (1,7,9),true,(32441/200000)⟩⟩,
   .regular ⟨.polynomial 15,[17, 336, 379, 6, 320],⟨areaIndex (4,7,9),true,(127169/1000000)⟩⟩, .regular ⟨.polynomial 20,[16, 383, 359, 395, 370, 390, 318],⟨areaIndex (0,4,6),true,(113971/500000)⟩⟩,
   .regular ⟨.polynomial 21,[12, 396, 23, 391, 377, 384, 319],⟨areaIndex (0,6,9),true,(36103/250000)⟩⟩, .regular ⟨.polynomial 66,[42, 382, 354, 22, 378, 35, 314],⟨areaIndex (0,2,7),true,(183099/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[340, 400, 383, 377, 56, 376, 318],⟨areaIndex (0,5,7),true,(10923/50000)⟩⟩, .regular ⟨.polynomial 78,[379, 29, 228, 19, 377, 363, 257],⟨areaIndex (1,4,7),true,(141501/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[401, 34, 27, 395, 58, 11, 334],⟨areaIndex (2,5,6),true,(202019/1000000)⟩⟩, .regular ⟨.polynomial 69,[403, 343, 379, 59, 26, 15, 319],⟨areaIndex (0,3,7),true,(26883/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(26883/125000)⟩, ⟨areaIndex (2,5,6),true,(202019/1000000)⟩, ⟨areaIndex (1,4,7),true,(141501/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(10923/50000)⟩, ⟨areaIndex (0,2,7),true,(183099/1000000)⟩, ⟨areaIndex (0,6,9),true,(36103/250000)⟩,
   ⟨areaIndex (0,4,6),true,(113971/500000)⟩, ⟨areaIndex (4,7,9),true,(127169/1000000)⟩, ⟨areaIndex (1,7,9),true,(32441/200000)⟩,
   ⟨areaIndex (2,5,8),true,(137573/1000000)⟩, ⟨areaIndex (1,4,8),true,(201597/1000000)⟩, ⟨areaIndex (2,3,7),true,(23281/250000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 70,[402, 397, 13],⟨areaIndex (0,1,2),true,(280761/1000000)⟩⟩, .regular ⟨.polynomial 33,[403, 7, 377],⟨areaIndex (0,1,4),true,(206971/500000)⟩⟩,
   .regular ⟨.polynomial 34,[404, 7, 14],⟨areaIndex (0,1,9),true,(366561/1000000)⟩⟩, .regular ⟨.polynomial 71,[45, 390, 10],⟨areaIndex (0,4,9),true,(232733/500000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 391, 348],⟨areaIndex (0,5,9),true,(20223/50000)⟩⟩, .regular ⟨.polynomial 38,[50, 7, 370],⟨areaIndex (1,2,4),true,(400619/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[19, 381, 7],⟨areaIndex (1,2,5),true,(19489/50000)⟩⟩, .regular ⟨.polynomial 46,[46, 14, 58],⟨areaIndex (4,6,9),true,(188671/500000)⟩⟩,
   .support 73 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [27, 322] ⟨areaIndex (4,8,9),true,(38413/200000)⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,3,4, false⟩,[349, 22, 406, 411, 306, 391, 380],⟨areaIndex (3,4,6),true,(66049/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,4,8, false⟩,[350, 23, 407, 412, 402, 20, 29],⟨areaIndex (4,6,8),true,(168809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[351, 24, 408, 413, 14, 32, 43],⟨areaIndex (5,6,7),true,(13557/62500)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(13557/62500)⟩, ⟨areaIndex (4,6,8),true,(168809/1000000)⟩, ⟨areaIndex (3,4,6),true,(66049/500000)⟩,
   ⟨areaIndex (4,8,9),true,(38413/200000)⟩, ⟨areaIndex (4,6,9),true,(188671/500000)⟩, ⟨areaIndex (1,2,5),true,(19489/50000)⟩,
   ⟨areaIndex (1,2,4),true,(400619/1000000)⟩, ⟨areaIndex (0,5,9),true,(20223/50000)⟩, ⟨areaIndex (0,4,9),true,(232733/500000)⟩,
   ⟨areaIndex (0,1,9),true,(366561/1000000)⟩, ⟨areaIndex (0,1,4),true,(206971/500000)⟩, ⟨areaIndex (0,1,2),true,(280761/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[352, 25, 409, 414, 399, 20, 372],⟨areaIndex (6,7,9),true,(53897/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[256, 385, 46, 415, 12, 58],⟨areaIndex (1,2,6),true,(23693/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,5,8, true⟩,[257, 386, 47, 416, 402, 388, 359],⟨areaIndex (5,6,8),true,(135441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[350, 26, 15, 19, 407, 34, 370],⟨areaIndex (4,7,8),true,(7691/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[346, 364, 404, 408, 15, 10, 9],⟨areaIndex (1,2,8),true,(320003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,6, true⟩,[346, 24, 404, 59, 414, 37, 53],⟨areaIndex (2,6,7),true,(26771/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[346, 362, 405, 21, 17, 11, 401],⟨areaIndex (1,2,7),true,(166167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[347, 363, 406, 22, 16, 48],⟨areaIndex (1,7,9),true,(5069/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[348, 364, 407, 23, 16, 34],⟨areaIndex (4,7,9),true,(31807/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[348, 32, 401, 2, 19, 419, 318],⟨areaIndex (0,4,7),true,(122657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[344, 56, 2, 402, 422, 305, 46],⟨areaIndex (0,7,8),true,(84739/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[345, 57, 3, 403, 399, 13, 15],⟨areaIndex (4,6,7),true,(17817/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(17817/125000)⟩, ⟨areaIndex (0,7,8),true,(84739/500000)⟩, ⟨areaIndex (0,4,7),true,(122657/500000)⟩,
   ⟨areaIndex (4,7,9),true,(31807/250000)⟩, ⟨areaIndex (1,7,9),true,(5069/31250)⟩, ⟨areaIndex (1,2,7),true,(166167/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(26771/200000)⟩, ⟨areaIndex (1,2,8),true,(320003/1000000)⟩, ⟨areaIndex (4,7,8),true,(7691/50000)⟩,
   ⟨areaIndex (5,6,8),true,(135441/1000000)⟩, ⟨areaIndex (1,2,6),true,(23693/250000)⟩, ⟨areaIndex (6,7,9),true,(53897/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[345, 279, 399, 400, 404, 255, 41],⟨areaIndex (3,6,7),true,(121163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[266, 13, 397, 400, 54, 5],⟨areaIndex (1,6,9),true,(129151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[267, 14, 398, 401, 409, 44, 386],⟨areaIndex (2,6,9),true,(25711/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[344, 375, 36, 46, 394, 381, 43],⟨areaIndex (3,8,9),true,(208133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[285, 4, 10, 393, 395, 382, 43],⟨areaIndex (3,7,9),true,(261/2000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,6, false⟩,[345, 13, 390, 394, 426, 35, 59],⟨areaIndex (0,6,7),true,(121137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[346, 14, 391, 395, 396, 39],⟨areaIndex (2,5,7),true,(36621/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[339, 16, 20, 379, 262, 48, 6],⟨areaIndex (3,7,8),true,(165069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,6, false⟩,[257, 377, 16, 380, 38, 422, 2],⟨areaIndex (0,6,8),true,(117809/1000000)⟩⟩, .regular ⟨.polynomial 50,[405, 20],⟨areaIndex (1,5,9),true,(176911/250000)⟩⟩,
   .regular ⟨.polynomial 74,[436, 431, 20],⟨areaIndex (0,1,2),true,(70193/250000)⟩⟩, .regular ⟨.polynomial 51,[437, 5, 407],⟨areaIndex (0,1,7),true,(307137/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(307137/1000000)⟩, ⟨areaIndex (0,1,2),true,(70193/250000)⟩, ⟨areaIndex (1,5,9),true,(176911/250000)⟩,
   ⟨areaIndex (0,6,8),true,(117809/1000000)⟩, ⟨areaIndex (3,7,8),true,(165069/1000000)⟩, ⟨areaIndex (2,5,7),true,(36621/250000)⟩,
   ⟨areaIndex (0,6,7),true,(121137/1000000)⟩, ⟨areaIndex (3,7,9),true,(261/2000)⟩, ⟨areaIndex (3,8,9),true,(208133/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(25711/200000)⟩, ⟨areaIndex (1,6,9),true,(129151/1000000)⟩, ⟨areaIndex (3,6,7),true,(121163/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 52,[438, 41, 10],⟨areaIndex (0,1,9),true,(366563/1000000)⟩⟩, .regular ⟨.polynomial 53,[15, 424, 16],⟨areaIndex (0,4,9),true,(232771/500000)⟩⟩,
   .regular ⟨.polynomial 54,[15, 425, 379],⟨areaIndex (0,8,9),true,(177739/500000)⟩⟩, .regular ⟨.polynomial 55,[20, 41, 404],⟨areaIndex (1,2,4),true,(100167/250000)⟩⟩,
   .regular ⟨.polynomial 75,[26, 415, 41],⟨areaIndex (1,2,5),true,(389791/1000000)⟩⟩, .regular ⟨.polynomial 56,[416, 413, 29],⟨areaIndex (1,5,7),true,(12591/31250)⟩⟩,
   .regular ⟨.polynomial 57,[407, 24, 18],⟨areaIndex (2,4,6),true,(369391/1000000)⟩⟩, .regular ⟨.polynomial 58,[408, 404, 27],⟨areaIndex (2,4,8),true,(16991/50000)⟩⟩,
   .regular ⟨.polynomial 59,[13, 404, 388],⟨areaIndex (2,5,9),true,(83121/250000)⟩⟩, .regular ⟨.polynomial 60,[397, 13, 390],⟨areaIndex (3,5,7),true,(351069/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[398, 18, 389],⟨areaIndex (3,5,9),true,(394133/1000000)⟩⟩, .regular ⟨.polynomial 80,[22, 18, 34],⟨areaIndex (3,6,9),true,(359457/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(359457/1000000)⟩, ⟨areaIndex (3,5,9),true,(394133/1000000)⟩, ⟨areaIndex (3,5,7),true,(351069/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(83121/250000)⟩, ⟨areaIndex (2,4,8),true,(16991/50000)⟩, ⟨areaIndex (2,4,6),true,(369391/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(12591/31250)⟩, ⟨areaIndex (1,2,5),true,(389791/1000000)⟩, ⟨areaIndex (1,2,4),true,(100167/250000)⟩,
   ⟨areaIndex (0,8,9),true,(177739/500000)⟩, ⟨areaIndex (0,4,9),true,(232771/500000)⟩, ⟨areaIndex (0,1,9),true,(366563/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 76,[396, 39, 391],⟨areaIndex (4,5,9),true,(75613/200000)⟩⟩, .regular ⟨.polynomial 63,[14, 421, 451, 30, 292],⟨areaIndex (1,2,6),true,(18957/200000)⟩⟩,
   .regular ⟨.polynomial 64,[425, 30, 16, 422, 291],⟨areaIndex (1,6,9),true,(2018/15625)⟩⟩, .regular ⟨.polynomial 77,[422, 20, 421, 416, 368],⟨areaIndex (2,3,7),true,(46563/500000)⟩⟩,
   .regular ⟨.polynomial 81,[50, 8, 444, 12, 386],⟨areaIndex (1,4,8),true,(202029/1000000)⟩⟩, .regular ⟨.polynomial 13,[36, 396, 427, 412, 372],⟨areaIndex (2,5,8),true,(137593/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[17, 398, 441, 20, 382],⟨areaIndex (1,7,9),true,(162209/1000000)⟩⟩, .regular ⟨.polynomial 15,[17, 399, 442, 6, 383],⟨areaIndex (4,7,9),true,(127387/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 446, 422, 458, 433, 453, 381],⟨areaIndex (0,4,6),true,(227963/1000000)⟩⟩, .regular ⟨.polynomial 21,[12, 459, 23, 454, 440, 447, 382],⟨areaIndex (0,6,9),true,(28883/200000)⟩⟩,
   .regular ⟨.polynomial 66,[41, 445, 417, 22, 441, 35, 377],⟨areaIndex (0,2,7),true,(36627/200000)⟩⟩, .regular ⟨.polynomial 23,[403, 463, 446, 440, 54, 439, 381],⟨areaIndex (0,5,7),true,(109233/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(109233/500000)⟩, ⟨areaIndex (0,2,7),true,(36627/200000)⟩, ⟨areaIndex (0,6,9),true,(28883/200000)⟩,
   ⟨areaIndex (0,4,6),true,(227963/1000000)⟩, ⟨areaIndex (4,7,9),true,(127387/1000000)⟩, ⟨areaIndex (1,7,9),true,(162209/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(137593/1000000)⟩, ⟨areaIndex (1,4,8),true,(202029/1000000)⟩, ⟨areaIndex (2,3,7),true,(46563/500000)⟩,
   ⟨areaIndex (1,6,9),true,(2018/15625)⟩, ⟨areaIndex (1,2,6),true,(18957/200000)⟩, ⟨areaIndex (4,5,9),true,(75613/200000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 78,[442, 29, 291, 19, 440, 426, 320],⟨areaIndex (1,4,7),true,(5661/40000)⟩⟩, .regular ⟨.polynomial 30,[464, 34, 27, 458, 56, 11, 397],⟨areaIndex (2,5,6),true,(40409/200000)⟩⟩,
   .regular ⟨.polynomial 69,[466, 406, 442, 57, 26, 15, 382],⟨areaIndex (0,3,7),true,(107881/500000)⟩⟩, .regular ⟨.polynomial 70,[465, 460, 13],⟨areaIndex (0,1,2),true,(56157/200000)⟩⟩,
   .regular ⟨.polynomial 33,[466, 7, 440],⟨areaIndex (0,1,4),true,(413963/1000000)⟩⟩, .regular ⟨.polynomial 34,[467, 7, 14],⟨areaIndex (0,1,9),true,(366567/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[44, 453, 10],⟨areaIndex (0,4,9),true,(465701/1000000)⟩⟩, .regular ⟨.polynomial 36,[7, 454, 411],⟨areaIndex (0,5,9),true,(202233/500000)⟩⟩,
   .regular ⟨.polynomial 38,[49, 7, 433],⟨areaIndex (1,2,4),true,(100173/250000)⟩⟩, .regular ⟨.polynomial 39,[19, 444, 7],⟨areaIndex (1,2,5),true,(38983/100000)⟩⟩,
   .regular ⟨.polynomial 46,[46, 14, 57],⟨areaIndex (4,6,9),true,(377717/1000000)⟩⟩, .support 73 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [27, 385] ⟨areaIndex (4,8,9),true,(192521/1000000)⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(192521/1000000)⟩, ⟨areaIndex (4,6,9),true,(377717/1000000)⟩, ⟨areaIndex (1,2,5),true,(38983/100000)⟩,
   ⟨areaIndex (1,2,4),true,(100173/250000)⟩, ⟨areaIndex (0,5,9),true,(202233/500000)⟩, ⟨areaIndex (0,4,9),true,(465701/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(366567/1000000)⟩, ⟨areaIndex (0,1,4),true,(413963/1000000)⟩, ⟨areaIndex (0,1,2),true,(56157/200000)⟩,
   ⟨areaIndex (0,3,7),true,(107881/500000)⟩, ⟨areaIndex (2,5,6),true,(40409/200000)⟩, ⟨areaIndex (1,4,7),true,(5661/40000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,3,4, false⟩,[412, 22, 469, 474, 369, 454, 443],⟨areaIndex (3,4,6),true,(132099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,4,8, false⟩,[413, 23, 470, 475, 465, 20, 29],⟨areaIndex (4,6,8),true,(169073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[414, 24, 471, 476, 14, 32, 43],⟨areaIndex (5,6,7),true,(216987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[415, 25, 472, 477, 462, 20, 435],⟨areaIndex (6,7,9),true,(21559/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[319, 448, 46, 478, 12, 57],⟨areaIndex (1,2,6),true,(23697/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,5,8, true⟩,[320, 449, 47, 479, 465, 451, 422],⟨areaIndex (5,6,8),true,(135451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[413, 26, 15, 19, 470, 34, 433],⟨areaIndex (4,7,8),true,(154217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[409, 427, 467, 471, 15, 10, 9],⟨areaIndex (1,2,8),true,(8001/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,6, true⟩,[409, 24, 467, 58, 477, 37, 53],⟨areaIndex (2,6,7),true,(133889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[409, 425, 468, 21, 17, 11, 464],⟨areaIndex (1,2,7),true,(83089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[410, 426, 469, 22, 16, 48],⟨areaIndex (1,7,9),true,(16221/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[411, 427, 470, 23, 16, 34],⟨areaIndex (4,7,9),true,(127411/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(127411/1000000)⟩, ⟨areaIndex (1,7,9),true,(16221/100000)⟩, ⟨areaIndex (1,2,7),true,(83089/500000)⟩,
   ⟨areaIndex (2,6,7),true,(133889/1000000)⟩, ⟨areaIndex (1,2,8),true,(8001/25000)⟩, ⟨areaIndex (4,7,8),true,(154217/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(135451/1000000)⟩, ⟨areaIndex (1,2,6),true,(23697/250000)⟩, ⟨areaIndex (6,7,9),true,(21559/200000)⟩,
   ⟨areaIndex (5,6,7),true,(216987/1000000)⟩, ⟨areaIndex (4,6,8),true,(169073/1000000)⟩, ⟨areaIndex (3,4,6),true,(132099/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[411, 32, 464, 2, 19, 482, 381],⟨areaIndex (0,4,7),true,(122659/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[407, 56, 2, 465, 485, 368, 46],⟨areaIndex (0,7,8),true,(169493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[408, 57, 3, 466, 462, 13, 15],⟨areaIndex (4,6,7),true,(142589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[408, 342, 462, 463, 467, 318, 41],⟨areaIndex (3,6,7),true,(121221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[329, 13, 460, 463, 471, 43, 448],⟨areaIndex (2,6,9),true,(128557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[406, 437, 35, 45, 456, 443, 42],⟨areaIndex (3,8,9),true,(26149/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[347, 3, 9, 455, 457, 444, 42],⟨areaIndex (3,7,9),true,(130537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,6, false⟩,[407, 12, 452, 456, 488, 34, 58],⟨areaIndex (0,6,7),true,(15143/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[408, 13, 453, 457, 458, 38],⟨areaIndex (2,5,7),true,(18311/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[401, 15, 19, 441, 324, 47, 5],⟨areaIndex (3,7,8),true,(33061/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,6, false⟩,[319, 439, 15, 442, 37, 484, 2],⟨areaIndex (0,6,8),true,(117813/1000000)⟩⟩, .regular ⟨.polynomial 50,[467, 19],⟨areaIndex (1,5,9),true,(141529/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(141529/200000)⟩, ⟨areaIndex (0,6,8),true,(117813/1000000)⟩, ⟨areaIndex (3,7,8),true,(33061/200000)⟩,
   ⟨areaIndex (2,5,7),true,(18311/125000)⟩, ⟨areaIndex (0,6,7),true,(15143/125000)⟩, ⟨areaIndex (3,7,9),true,(130537/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(26149/125000)⟩, ⟨areaIndex (2,6,9),true,(128557/1000000)⟩, ⟨areaIndex (3,6,7),true,(121221/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(142589/1000000)⟩, ⟨areaIndex (0,7,8),true,(169493/1000000)⟩, ⟨areaIndex (0,4,7),true,(122659/500000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 74,[498, 493, 19],⟨areaIndex (0,1,2),true,(70197/250000)⟩⟩, .regular ⟨.polynomial 51,[499, 5, 469],⟨areaIndex (0,1,7),true,(38393/125000)⟩⟩,
   .regular ⟨.polynomial 53,[13, 485, 14],⟨areaIndex (0,4,9),true,(465729/1000000)⟩⟩, .regular ⟨.polynomial 54,[13, 486, 440],⟨areaIndex (0,8,9),true,(355493/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[18, 39, 465],⟨areaIndex (1,2,4),true,(400703/1000000)⟩⟩, .regular ⟨.polynomial 75,[24, 476, 39],⟨areaIndex (1,2,5),true,(389833/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[477, 474, 27],⟨areaIndex (1,5,7),true,(402987/1000000)⟩⟩, .regular ⟨.polynomial 57,[468, 22, 16],⟨areaIndex (2,4,6),true,(184739/500000)⟩⟩,
   .regular ⟨.polynomial 58,[469, 465, 25],⟨areaIndex (2,4,8),true,(340217/1000000)⟩⟩, .regular ⟨.polynomial 59,[12, 465, 449],⟨areaIndex (2,5,9),true,(41561/125000)⟩⟩,
   .regular ⟨.polynomial 60,[458, 12, 451],⟨areaIndex (3,5,7),true,(70261/200000)⟩⟩, .regular ⟨.polynomial 61,[459, 17, 450],⟨areaIndex (3,5,9),true,(49399/125000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(49399/125000)⟩, ⟨areaIndex (3,5,7),true,(70261/200000)⟩, ⟨areaIndex (2,5,9),true,(41561/125000)⟩,
   ⟨areaIndex (2,4,8),true,(340217/1000000)⟩, ⟨areaIndex (2,4,6),true,(184739/500000)⟩, ⟨areaIndex (1,5,7),true,(402987/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(389833/1000000)⟩, ⟨areaIndex (1,2,4),true,(400703/1000000)⟩, ⟨areaIndex (0,8,9),true,(355493/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(465729/1000000)⟩, ⟨areaIndex (0,1,7),true,(38393/125000)⟩, ⟨areaIndex (0,1,2),true,(70197/250000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 80,[20, 17, 32],⟨areaIndex (3,6,9),true,(359553/1000000)⟩⟩, .regular ⟨.polynomial 76,[457, 37, 452],⟨areaIndex (4,5,9),true,(378521/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[13, 482, 512, 28, 353],⟨areaIndex (1,2,6),true,(94791/1000000)⟩⟩, .regular ⟨.polynomial 77,[482, 18, 481, 476, 428],⟨areaIndex (2,3,7),true,(93127/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[47, 7, 504, 11, 446],⟨areaIndex (1,4,8),true,(202227/1000000)⟩⟩, .regular ⟨.polynomial 13,[33, 456, 487, 472, 432],⟨areaIndex (2,5,8),true,(68799/500000)⟩⟩,
   .regular ⟨.polynomial 15,[15, 458, 501, 4, 442],⟨areaIndex (4,7,9),true,(25497/200000)⟩⟩, .regular ⟨.polynomial 20,[14, 505, 481, 517, 492, 512, 440],⟨areaIndex (0,4,6),true,(227967/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[36, 503, 475, 18, 499, 30, 435],⟨areaIndex (0,2,7),true,(22893/125000)⟩⟩, .regular ⟨.polynomial 23,[461, 521, 504, 498, 49, 497, 439],⟨areaIndex (0,5,7),true,(218467/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[500, 25, 349, 16, 498, 484, 378],⟨areaIndex (1,4,7),true,(141531/1000000)⟩⟩, .regular ⟨.polynomial 30,[522, 30, 23, 516, 51, 8, 455],⟨areaIndex (2,5,6),true,(4041/20000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,5,6),true,(4041/20000)⟩, ⟨areaIndex (1,4,7),true,(141531/1000000)⟩, ⟨areaIndex (0,5,7),true,(218467/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(22893/125000)⟩, ⟨areaIndex (0,4,6),true,(227967/1000000)⟩, ⟨areaIndex (4,7,9),true,(25497/200000)⟩,
   ⟨areaIndex (2,5,8),true,(68799/500000)⟩, ⟨areaIndex (1,4,8),true,(202227/1000000)⟩, ⟨areaIndex (2,3,7),true,(93127/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(94791/1000000)⟩, ⟨areaIndex (4,5,9),true,(378521/1000000)⟩, ⟨areaIndex (3,6,9),true,(359553/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 69,[524, 464, 500, 52, 22, 12, 440],⟨areaIndex (0,3,7),true,(216121/1000000)⟩⟩, .regular ⟨.polynomial 70,[523, 518, 10],⟨areaIndex (0,1,2),true,(280791/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[524, 6, 498],⟨areaIndex (0,1,4),true,(413967/1000000)⟩⟩, .regular ⟨.polynomial 71,[38, 510, 8],⟨areaIndex (0,4,9),true,(465803/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 511, 468],⟨areaIndex (0,5,9),true,(404467/1000000)⟩⟩, .regular ⟨.polynomial 38,[43, 6, 490],⟨areaIndex (1,2,4),true,(400709/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 501, 6],⟨areaIndex (1,2,5),true,(389841/1000000)⟩⟩, .regular ⟨.polynomial 46,[40, 12, 51],⟨areaIndex (4,6,9),true,(377869/1000000)⟩⟩,
   .support 73 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [23, 442] ⟨areaIndex (4,8,9),true,(96373/500000)⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,4,8, false⟩,[469, 18, 526, 531, 521, 16, 24],⟨areaIndex (4,6,8),true,(423/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[470, 19, 527, 532, 12, 27, 37],⟨areaIndex (5,6,7),true,(108503/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,5,8, true⟩,[374, 503, 39, 533, 519, 505, 476],⟨areaIndex (5,6,8),true,(67727/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(67727/500000)⟩, ⟨areaIndex (5,6,7),true,(108503/500000)⟩, ⟨areaIndex (4,6,8),true,(423/2500)⟩,
   ⟨areaIndex (4,8,9),true,(96373/500000)⟩, ⟨areaIndex (4,6,9),true,(377869/1000000)⟩, ⟨areaIndex (1,2,5),true,(389841/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(400709/1000000)⟩, ⟨areaIndex (0,5,9),true,(404467/1000000)⟩, ⟨areaIndex (0,4,9),true,(465803/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(413967/1000000)⟩, ⟨areaIndex (0,1,2),true,(280791/1000000)⟩, ⟨areaIndex (0,3,7),true,(216121/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[467, 20, 11, 15, 524, 27, 487],⟨areaIndex (4,7,8),true,(77209/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[463, 481, 521, 525, 11, 7, 6],⟨areaIndex (1,2,8),true,(320049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,6, true⟩,[463, 19, 521, 49, 531, 30, 45],⟨areaIndex (2,6,7),true,(133899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[463, 479, 522, 17, 13, 8, 518],⟨areaIndex (1,2,7),true,(166181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[464, 480, 523, 18, 12, 26],⟨areaIndex (4,7,9),true,(15937/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[464, 25, 517, 1, 14, 535, 434],⟨areaIndex (0,4,7),true,(245319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[460, 47, 55, 518, 538, 421, 38],⟨areaIndex (0,7,8),true,(169499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[461, 48, 56, 519, 515, 66, 11],⟨areaIndex (4,6,7),true,(142611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[461, 395, 515, 516, 520, 371, 33],⟨areaIndex (3,6,7),true,(60623/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[382, 10, 513, 516, 524, 35, 501],⟨areaIndex (2,6,9),true,(64279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[459, 490, 28, 37, 509, 496, 34],⟨areaIndex (3,8,9),true,(209737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[400, 3, 8, 508, 510, 497, 34],⟨areaIndex (3,7,9),true,(130551/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(130551/1000000)⟩, ⟨areaIndex (3,8,9),true,(209737/1000000)⟩, ⟨areaIndex (2,6,9),true,(64279/500000)⟩,
   ⟨areaIndex (3,6,7),true,(60623/500000)⟩, ⟨areaIndex (4,6,7),true,(142611/1000000)⟩, ⟨areaIndex (0,7,8),true,(169499/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(245319/1000000)⟩, ⟨areaIndex (4,7,9),true,(15937/125000)⟩, ⟨areaIndex (1,2,7),true,(166181/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(133899/1000000)⟩, ⟨areaIndex (1,2,8),true,(320049/1000000)⟩, ⟨areaIndex (4,7,8),true,(77209/500000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,0,6, false⟩,[460, 11, 505, 509, 541, 28, 49],⟨areaIndex (0,6,7),true,(24229/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[461, 12, 506, 510, 511, 31],⟨areaIndex (2,5,7),true,(146489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[454, 14, 16, 494, 377, 39, 5],⟨areaIndex (3,7,8),true,(41353/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,6, false⟩,[372, 492, 14, 495, 31, 537, 2],⟨areaIndex (0,6,8),true,(58907/500000)⟩⟩,
   .regular ⟨.polynomial 51,[550, 3, 520],⟨areaIndex (0,1,7),true,(61429/200000)⟩⟩, .regular ⟨.polynomial 53,[11, 536, 12],⟨areaIndex (0,4,9),true,(93163/200000)⟩⟩,
   .regular ⟨.polynomial 54,[11, 537, 491],⟨areaIndex (0,8,9),true,(355499/1000000)⟩⟩, .regular ⟨.polynomial 55,[15, 32, 516],⟨areaIndex (1,2,4),true,(50089/125000)⟩⟩,
   .regular ⟨.polynomial 57,[517, 17, 12],⟨areaIndex (2,4,6),true,(36951/100000)⟩⟩, .regular ⟨.polynomial 58,[518, 514, 20],⟨areaIndex (2,4,8),true,(170209/500000)⟩⟩,
   .regular ⟨.polynomial 60,[506, 7, 499],⟨areaIndex (3,5,7),true,(87853/250000)⟩⟩, .regular ⟨.polynomial 61,[507, 12, 498],⟨areaIndex (3,5,9),true,(395737/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(395737/1000000)⟩, ⟨areaIndex (3,5,7),true,(87853/250000)⟩, ⟨areaIndex (2,4,8),true,(170209/500000)⟩,
   ⟨areaIndex (2,4,6),true,(36951/100000)⟩, ⟨areaIndex (1,2,4),true,(50089/125000)⟩, ⟨areaIndex (0,8,9),true,(355499/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(93163/200000)⟩, ⟨areaIndex (0,1,7),true,(61429/200000)⟩, ⟨areaIndex (0,6,8),true,(58907/500000)⟩,
   ⟨areaIndex (3,7,8),true,(41353/250000)⟩, ⟨areaIndex (2,5,7),true,(146489/1000000)⟩, ⟨areaIndex (0,6,7),true,(24229/200000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 80,[15, 12, 80],⟨areaIndex (3,6,9),true,(44949/125000)⟩⟩, .regular ⟨.polynomial 76,[505, 28, 500],⟨areaIndex (4,5,9),true,(189373/500000)⟩⟩,
   .regular ⟨.polynomial 63,[36, 530, 560, 22, 401],⟨areaIndex (1,2,6),true,(11849/125000)⟩⟩, .regular ⟨.polynomial 81,[36, 5, 551, 7, 493],⟨areaIndex (1,4,8),true,(50581/250000)⟩⟩,
   .regular ⟨.polynomial 13,[26, 503, 534, 519, 479],⟨areaIndex (2,5,8),true,(137599/1000000)⟩⟩, .regular ⟨.polynomial 15,[11, 505, 548, 3, 489],⟨areaIndex (4,7,9),true,(31883/250000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 552, 528, 564, 539, 559, 487],⟨areaIndex (0,4,6),true,(227969/1000000)⟩⟩, .regular ⟨.polynomial 66,[29, 550, 522, 14, 546, 24, 482],⟨areaIndex (0,2,7),true,(183147/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[546, 18, 395, 37, 544, 530, 424],⟨areaIndex (1,4,7),true,(35383/250000)⟩⟩, .regular ⟨.polynomial 30,[568, 23, 69, 562, 40, 6, 501],⟨areaIndex (2,5,6),true,(202051/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[570, 510, 546, 41, 17, 10, 486],⟨areaIndex (0,3,7),true,(13519/62500)⟩⟩, .regular ⟨.polynomial 70,[569, 564, 8],⟨areaIndex (0,1,2),true,(35099/125000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(35099/125000)⟩, ⟨areaIndex (0,3,7),true,(13519/62500)⟩, ⟨areaIndex (2,5,6),true,(202051/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(35383/250000)⟩, ⟨areaIndex (0,2,7),true,(183147/1000000)⟩, ⟨areaIndex (0,4,6),true,(227969/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(31883/250000)⟩, ⟨areaIndex (2,5,8),true,(137599/1000000)⟩, ⟨areaIndex (1,4,8),true,(50581/250000)⟩,
   ⟨areaIndex (1,2,6),true,(11849/125000)⟩, ⟨areaIndex (4,5,9),true,(189373/500000)⟩, ⟨areaIndex (3,6,9),true,(44949/125000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 71,[30, 555, 6],⟨areaIndex (0,4,9),true,(465851/1000000)⟩⟩, .regular ⟨.polynomial 38,[33, 4, 534],⟨areaIndex (1,2,4),true,(400713/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 545, 4],⟨areaIndex (1,2,5),true,(389843/1000000)⟩⟩, .regular ⟨.polynomial 46,[31, 9, 95],⟨areaIndex (4,6,9),true,(188969/500000)⟩⟩,
   .support 73 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [18, 486] ⟨areaIndex (4,8,9),true,(9643/50000)⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,4,8, false⟩,[513, 14, 570, 575, 565, 13, 19],⟨areaIndex (4,6,8),true,(10579/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[509, 62, 7, 10, 566, 20, 529],⟨areaIndex (4,7,8),true,(3863/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[505, 523, 563, 567, 7, 5, 4],⟨areaIndex (1,2,8),true,(320051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,6, true⟩,[505, 14, 563, 38, 573, 23, 34],⟨areaIndex (2,6,7),true,(133903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[505, 521, 564, 59, 8, 19],⟨areaIndex (4,7,9),true,(127537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[500, 34, 95, 558, 578, 461, 27],⟨areaIndex (0,7,8),true,(169501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[501, 35, 96, 559, 555, 106, 7],⟨areaIndex (4,6,7),true,(7131/50000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(7131/50000)⟩, ⟨areaIndex (0,7,8),true,(169501/1000000)⟩, ⟨areaIndex (4,7,9),true,(127537/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(133903/1000000)⟩, ⟨areaIndex (1,2,8),true,(320051/1000000)⟩, ⟨areaIndex (4,7,8),true,(3863/25000)⟩,
   ⟨areaIndex (4,6,8),true,(10579/62500)⟩, ⟨areaIndex (4,8,9),true,(9643/50000)⟩, ⟨areaIndex (4,6,9),true,(188969/500000)⟩,
   ⟨areaIndex (1,2,5),true,(389843/1000000)⟩, ⟨areaIndex (1,2,4),true,(400713/1000000)⟩, ⟨areaIndex (0,4,9),true,(465851/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[501, 435, 555, 556, 560, 411, 25],⟨areaIndex (3,6,7),true,(121257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[498, 529, 20, 27, 548, 535, 25],⟨areaIndex (3,8,9),true,(6563/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[439, 2, 5, 547, 549, 536, 25],⟨areaIndex (3,7,9),true,(32639/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,6, false⟩,[499, 8, 544, 548, 580, 20, 35],⟨areaIndex (0,6,7),true,(60573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[492, 52, 10, 532, 415, 29, 3],⟨areaIndex (3,7,8),true,(82731/500000)⟩⟩, .regular ⟨.polynomial 51,[587, 1, 557],⟨areaIndex (0,1,7),true,(153573/500000)⟩⟩,
   .regular ⟨.polynomial 53,[48, 573, 8],⟨areaIndex (0,4,9),true,(7279/15625)⟩⟩, .regular ⟨.polynomial 57,[552, 10, 7],⟨areaIndex (2,4,6),true,(369523/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[553, 549, 13],⟨areaIndex (2,4,8),true,(8513/25000)⟩⟩, .regular ⟨.polynomial 60,[541, 4, 534],⟨areaIndex (3,5,7),true,(175731/500000)⟩⟩,
   .regular ⟨.polynomial 61,[542, 8, 533],⟨areaIndex (3,5,9),true,(24751/62500)⟩⟩, .regular ⟨.polynomial 80,[10, 8, 115],⟨areaIndex (3,6,9),true,(44951/125000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(44951/125000)⟩, ⟨areaIndex (3,5,9),true,(24751/62500)⟩, ⟨areaIndex (3,5,7),true,(175731/500000)⟩,
   ⟨areaIndex (2,4,8),true,(8513/25000)⟩, ⟨areaIndex (2,4,6),true,(369523/1000000)⟩, ⟨areaIndex (0,4,9),true,(7279/15625)⟩,
   ⟨areaIndex (0,1,7),true,(153573/500000)⟩, ⟨areaIndex (3,7,8),true,(82731/500000)⟩, ⟨areaIndex (0,6,7),true,(60573/500000)⟩,
   ⟨areaIndex (3,7,9),true,(32639/250000)⟩, ⟨areaIndex (3,8,9),true,(6563/31250)⟩, ⟨areaIndex (3,6,7),true,(121257/1000000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 76,[540, 19, 535],⟨areaIndex (4,5,9),true,(18943/50000)⟩⟩, .regular ⟨.polynomial 15,[6, 537, 580, 0, 521],⟨areaIndex (4,7,9),true,(25511/200000)⟩⟩,
   .regular ⟨.polynomial 66,[18, 581, 553, 8, 577, 15, 513],⟨areaIndex (0,2,7),true,(45787/250000)⟩⟩, .regular ⟨.polynomial 69,[599, 539, 575, 70, 9, 4, 515],⟨areaIndex (0,3,7),true,(216397/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[16, 2, 120],⟨areaIndex (4,6,9),true,(37797/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[532, 85, 1, 2, 589, 8, 552],⟨areaIndex (4,7,8),true,(154571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,6, true⟩,[527, 4, 585, 60, 595, 10, 56],⟨areaIndex (2,6,7),true,(26781/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[521, 16, 116, 579, 575, 126, 2],⟨areaIndex (4,6,7),true,(1141/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[521, 455, 575, 576, 580, 431, 10],⟨areaIndex (3,6,7),true,(60631/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[458, 1, 2, 566, 568, 555, 9],⟨areaIndex (3,7,9),true,(130559/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[582, 119, 0],⟨areaIndex (1,3,9),true,(385769/1000000)⟩⟩, .regular ⟨.polynomial 58,[568, 564, 5],⟨areaIndex (2,4,8),true,(340571/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(340571/1000000)⟩, ⟨areaIndex (1,3,9),true,(385769/1000000)⟩, ⟨areaIndex (3,7,9),true,(130559/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(60631/500000)⟩, ⟨areaIndex (4,6,7),true,(1141/8000)⟩, ⟨areaIndex (2,6,7),true,(26781/200000)⟩,
   ⟨areaIndex (4,7,8),true,(154571/1000000)⟩, ⟨areaIndex (4,6,9),true,(37797/100000)⟩, ⟨areaIndex (0,3,7),true,(216397/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(45787/250000)⟩, ⟨areaIndex (4,7,9),true,(25511/200000)⟩, ⟨areaIndex (4,5,9),true,(18943/50000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 80,[3, 2, 128],⟨areaIndex (3,6,9),true,(5619/15625)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(5619/15625)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(35099/125000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(153573/500000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(404467/1000000)⟩, ⟨areaIndex (1,2,6),true,(11849/125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(385769/1000000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(340571/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (3,5,7),false,(61173/100000)⟩,
   ⟨areaIndex (3,6,9),true,(5619/15625)⟩, ⟨areaIndex (6,7,9),true,(21559/200000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hsub : exported.all (state43.contains) = true := by decide +kernel
  intro e he
  exact hb44 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhhmpStage0
