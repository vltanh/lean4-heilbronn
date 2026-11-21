module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmHLm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhlmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((191389/500000),(298691/500000)), ((6027/40000),(201211/500000)), ((642981/1000000),(440357/500000)), ((319079/500000),(907/1000)), ((642981/1000000),(440357/500000)), ((196349/250000),(1)), ((54633/250000),(21453/40000)), ((128001/1000000),(171779/500000)), ((128221/250000),(393857/500000)), ((264889/1000000),(1427/2500)), ((6291/40000),(70551/200000)), ((649017/1000000),(892377/1000000)), ((397823/500000),(1)), ((31847/250000),(113817/250000))]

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
   Bracket.fact (0,2,6) false, Bracket.fact (1,3,6) true, Bracket.fact (0,4,6) false,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (6,7,8) true, Bracket.fact (0,3,6) false, Bracket.fact (0,6,7) true,
   Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,6,7) false,
   Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false, Bracket.fact (4,6,8) false,
   Bracket.fact (4,6,9) true, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (5,6,9) true, Bracket.fact (6,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (2,6,8) false, Bracket.fact (0,6,9) true, Bracket.fact (1,5,6) false,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true,
   Bracket.fact (6,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(323711274627/500000000000)⟩, ⟨areaIndex (3,5,9),false,(399308461/500000000)⟩, ⟨areaIndex (2,4,5),false,(440357/500000)⟩,
   ⟨areaIndex (1,8,9),false,(30283093389/40000000000)⟩, ⟨areaIndex (1,5,9),false,(9179225059/10000000000)⟩, ⟨areaIndex (1,5,8),false,(13461556179/40000000000)⟩,
   ⟨areaIndex (1,5,7),false,(72304429/100000000)⟩, ⟨areaIndex (1,3,9),false,(6621439619/10000000000)⟩, ⟨areaIndex (1,2,5),false,(730039/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(662145373/1000000000)⟩, ⟨areaIndex (0,5,9),false,(308611/500000)⟩, ⟨areaIndex (0,4,5),false,(135899014127/250000000000)⟩,
   ⟨areaIndex (0,3,5),false,(308611/500000)⟩, ⟨areaIndex (0,2,4),false,(440357/500000)⟩, ⟨areaIndex (0,2,3),false,(217516726813/250000000000)⟩,
   ⟨areaIndex (0,1,9),false,(11519379461/20000000000)⟩, ⟨areaIndex (0,1,5),false,(62095927921/250000000000)⟩, ⟨areaIndex (0,1,4),false,(86018128943/125000000000)⟩,
   ⟨areaIndex (0,1,3),false,(180494773699/250000000000)⟩, ⟨areaIndex (0,1,2),false,(218056078949/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(145113/500000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(51792487673/125000000000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(59643/500000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(14717592141/40000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(181536047391/250000000000)⟩, ⟨areaIndex (1,3,4),true,(40941789/250000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(12053671547/125000000000)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(7548484027/50000000000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(32483273187/250000000000)⟩,
   ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(642981/1000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,8),true,(4012678851/40000000000)⟩, ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(84779726517/250000000000)⟩, ⟨areaIndex (0,1,3),true,(842514763/2000000000)⟩,
   ⟨areaIndex (0,1,2),true,(279/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (323711274627/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (399308461/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (440357/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (30283093389/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (9179225059/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (13461556179/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (72304429/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (6621439619/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (730039/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (662145373/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (308611/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (135899014127/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (308611/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (440357/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (217516726813/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (11519379461/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (62095927921/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (86018128943/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (180494773699/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (218056078949/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,8) true true
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (145113/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (51792487673/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (59643/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (14717592141/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (181536047391/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (40941789/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (12053671547/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (7548484027/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (32483273187/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (642981/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (4012678851/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (84779726517/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (842514763/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,6⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,1,4,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,0,3,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,5,6,7,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨9,0,3,5,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 6 1 2 3 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 6 1 2 5 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 2 0 5 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 3 0 5 7 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 3 2 4 7 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 3 5 6 7 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 7 0 2 3 4

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 6 0 1 5 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 7 1 5 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 5 8 0 1 3 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 5 8 0 1 4 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,1,6,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,3,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,5,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,2,5,6)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,5,6,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,4,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (2,5,7,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,5,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def terms32 : SignedPoly := [((1),[(0,1,7),(0,1,2)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,2,7)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 7) (c := 9) (d := 2) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(1,6,7)]), ((1),[(6,7,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation35 : Relation := .fan (0,1,7) 6

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,1,9) 6

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,2,3) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (3,5,7) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨1,0,2,6,7⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,1,2,6)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,1,2) 6

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,5,7) 6

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (1,3,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[59, 57, 23],⟨areaIndex (0,5,9),true,(282429/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 37, 27],⟨areaIndex (2,4,8),false,(347357/500000)⟩⟩,
   .regular ⟨.polynomial 2,[75, 68, 73, 69, 21],⟨areaIndex (0,4,6),true,(20943/100000)⟩⟩, .regular ⟨.polynomial 3,[75, 65, 73, 66, 20],⟨areaIndex (0,5,7),true,(1669/12500)⟩⟩,
   .regular ⟨.polynomial 4,[79, 51, 76, 58, 19],⟨areaIndex (1,2,5),true,(35119/100000)⟩⟩, .regular ⟨.polynomial 5,[75, 54, 74, 55, 23],⟨areaIndex (1,7,8),true,(155107/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[54, 51, 53, 52, 12],⟨areaIndex (1,6,9),true,(50613/500000)⟩⟩, .regular ⟨.polynomial 7,[46, 40, 45, 43, 5],⟨areaIndex (2,5,7),true,(52677/500000)⟩⟩,
   .regular ⟨.polynomial 8,[60, 30, 55, 35, 9],⟨areaIndex (1,5,8),true,(165377/1000000)⟩⟩, .regular ⟨.polynomial 8,[61, 31, 56, 36, 14],⟨areaIndex (3,5,9),true,(196223/500000)⟩⟩,
   .regular ⟨.polynomial 9,[49, 34, 2, 36, 10],⟨areaIndex (2,5,8),true,(14353/125000)⟩⟩, .regular ⟨.polynomial 10,[60, 35, 5, 38, 16],⟨areaIndex (3,7,8),true,(7227/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(7227/50000)⟩, ⟨areaIndex (2,5,8),true,(14353/125000)⟩, ⟨areaIndex (3,5,9),true,(196223/500000)⟩,
   ⟨areaIndex (1,5,8),true,(165377/1000000)⟩, ⟨areaIndex (2,5,7),true,(52677/500000)⟩, ⟨areaIndex (1,6,9),true,(50613/500000)⟩,
   ⟨areaIndex (1,7,8),true,(155107/1000000)⟩, ⟨areaIndex (1,2,5),true,(35119/100000)⟩, ⟨areaIndex (0,5,7),true,(1669/12500)⟩,
   ⟨areaIndex (0,4,6),true,(20943/100000)⟩, ⟨areaIndex (2,4,8),false,(347357/500000)⟩, ⟨areaIndex (0,5,9),true,(282429/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[80, 35, 69, 59, 22],⟨areaIndex (1,7,9),true,(73303/500000)⟩⟩, .regular ⟨.polynomial 12,[77, 36, 70, 3, 23],⟨areaIndex (3,7,9),true,(10117/100000)⟩⟩,
   .regular ⟨.polynomial 13,[70, 74, 57, 85, 66, 80, 22],⟨areaIndex (0,3,6),true,(108227/500000)⟩⟩, .regular ⟨.polynomial 14,[50, 86, 62, 81, 69, 75, 23],⟨areaIndex (0,6,9),true,(67899/500000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 70, 39, 91, 73, 11, 26],⟨areaIndex (1,2,7),true,(1798/15625)⟩⟩, .regular ⟨.polynomial 16,[40, 91, 74, 69, 16, 67, 24],⟨areaIndex (0,5,7),true,(200823/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[56, 67, 51, 71, 55, 68, 27],⟨areaIndex (4,7,8),true,(57721/500000)⟩⟩, .regular ⟨.polynomial 18,[40, 71, 42, 70, 44, 69, 26],⟨areaIndex (5,6,7),true,(154237/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[64, 90, 85, 3, 87, 70, 34],⟨areaIndex (1,4,7),true,(62081/500000)⟩⟩, .regular ⟨.polynomial 20,[93, 55, 68, 87, 20, 76, 36],⟨areaIndex (2,5,6),true,(172677/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 54, 44, 5, 69, 55, 25],⟨areaIndex (2,5,7),true,(59851/500000)⟩⟩, .regular ⟨.polynomial 22,[97, 47, 73, 81, 93, 50, 28],⟨areaIndex (0,3,7),true,(21921/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(21921/100000)⟩, ⟨areaIndex (2,5,7),true,(59851/500000)⟩, ⟨areaIndex (2,5,6),true,(172677/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(62081/500000)⟩, ⟨areaIndex (5,6,7),true,(154237/1000000)⟩, ⟨areaIndex (4,7,8),true,(57721/500000)⟩,
   ⟨areaIndex (0,5,7),true,(200823/1000000)⟩, ⟨areaIndex (1,2,7),true,(1798/15625)⟩, ⟨areaIndex (0,6,9),true,(67899/500000)⟩,
   ⟨areaIndex (0,3,6),true,(108227/500000)⟩, ⟨areaIndex (3,7,9),true,(10117/100000)⟩, ⟨areaIndex (1,7,9),true,(73303/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[97, 48, 3, 82, 94, 50, 29],⟨areaIndex (0,4,7),true,(205123/1000000)⟩⟩, .regular ⟨.polynomial 24,[96, 9, 18],⟨areaIndex (0,1,9),true,(41253/125000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 83, 12],⟨areaIndex (0,3,9),true,(20669/50000)⟩⟩, .regular ⟨.polynomial 26,[9, 84, 50],⟨areaIndex (0,5,9),true,(386823/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[83, 76, 6],⟨areaIndex (1,2,5),true,(358677/1000000)⟩⟩, .regular ⟨.polynomial 28,[77, 75, 9],⟨areaIndex (1,5,7),true,(340237/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[68, 63, 11],⟨areaIndex (2,4,8),true,(150721/500000)⟩⟩, .regular ⟨.polynomial 30,[8, 63, 54],⟨areaIndex (2,5,9),true,(152851/500000)⟩⟩,
   .regular ⟨.polynomial 31,[59, 20, 56],⟨areaIndex (3,5,7),true,(16527/50000)⟩⟩, .support 32 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [103, 52] ⟨areaIndex (0,2,7),true,(8003/50000)⟩,
   .regular ⟨.polynomial 33,[65],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[54, 90, 101, 106, 17, 5, 12],⟨areaIndex (5,6,7),true,(184029/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(184029/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,7),true,(8003/50000)⟩,
   ⟨areaIndex (3,5,7),true,(16527/50000)⟩, ⟨areaIndex (2,5,9),true,(152851/500000)⟩, ⟨areaIndex (2,4,8),true,(150721/500000)⟩,
   ⟨areaIndex (1,5,7),true,(340237/1000000)⟩, ⟨areaIndex (1,2,5),true,(358677/1000000)⟩, ⟨areaIndex (0,5,9),true,(386823/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(20669/50000)⟩, ⟨areaIndex (0,1,9),true,(41253/125000)⟩, ⟨areaIndex (0,4,7),true,(205123/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,5,9, true⟩,[55, 91, 102, 107, 8, 83, 4],⟨areaIndex (5,6,9),true,(101451/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[56, 92, 103, 108, 94, 24, 69],⟨areaIndex (6,7,9),true,(104431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[52, 80, 14, 4, 99, 7, 67],⟨areaIndex (4,7,8),true,(36379/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[52, 77, 14, 5, 12, 79, 67],⟨areaIndex (3,7,9),true,(12683/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[51, 66, 98, 101, 110, 19, 10],⟨areaIndex (1,7,8),true,(93809/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[52, 67, 99, 102, 17, 71, 8],⟨areaIndex (3,7,8),true,(155231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[53, 68, 100, 103, 15, 70, 32],⟨areaIndex (3,8,9),true,(199041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,0,1, true⟩,[53, 66, 100, 25, 59, 58],⟨areaIndex (0,1,7),false,(219913/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[54, 67, 101, 26, 119, 15, 98],⟨areaIndex (1,2,7),true,(5033/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[55, 68, 102, 27, 117, 49],⟨areaIndex (1,5,7),false,(313647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[56, 69, 103, 28, 20, 93],⟨areaIndex (1,7,9),true,(77147/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,5, true⟩,[57, 70, 104, 29, 59, 48],⟨areaIndex (3,5,7),false,(325477/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(325477/500000)⟩, ⟨areaIndex (1,7,9),true,(77147/500000)⟩, ⟨areaIndex (1,5,7),false,(313647/500000)⟩,
   ⟨areaIndex (1,2,7),true,(5033/31250)⟩, ⟨areaIndex (0,1,7),false,(219913/500000)⟩, ⟨areaIndex (3,8,9),true,(199041/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(155231/1000000)⟩, ⟨areaIndex (1,7,8),true,(93809/500000)⟩, ⟨areaIndex (3,7,9),true,(12683/100000)⟩,
   ⟨areaIndex (4,7,8),true,(36379/250000)⟩, ⟨areaIndex (6,7,9),true,(104431/1000000)⟩, ⟨areaIndex (5,6,9),true,(101451/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[57, 90, 98, 3, 121, 115, 113],⟨areaIndex (0,4,7),true,(57843/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[3, 13, 95, 97, 96, 2],⟨areaIndex (1,6,9),true,(31441/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[4, 14, 96, 98, 104, 18, 82],⟨areaIndex (2,6,9),true,(62267/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[54, 71, 4, 10, 104, 80, 79],⟨areaIndex (3,4,7),true,(101693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,6, false⟩,[17, 79, 41, 93, 118, 37, 112],⟨areaIndex (0,6,8),true,(27157/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[18, 80, 42, 94, 97, 55],⟨areaIndex (2,4,8),false,(165953/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,6, false⟩,[0, 15, 87, 92, 120, 51, 1],⟨areaIndex (0,6,7),true,(111501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[7, 79, 13, 82, 40, 115, 0],⟨areaIndex (0,6,8),true,(354/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[57, 78, 13, 83, 21, 96],⟨areaIndex (2,3,8),false,(10702/15625)⟩⟩, .regular ⟨.polynomial 34,[103, 19],⟨areaIndex (1,5,9),true,(704281/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[129, 3, 104],⟨areaIndex (0,1,7),true,(297501/1000000)⟩⟩, .regular ⟨.polynomial 36,[130, 43, 9],⟨areaIndex (0,1,9),true,(177281/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(177281/500000)⟩, ⟨areaIndex (0,1,7),true,(297501/1000000)⟩, ⟨areaIndex (1,5,9),true,(704281/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(10702/15625)⟩, ⟨areaIndex (0,6,8),true,(354/3125)⟩, ⟨areaIndex (0,6,7),true,(111501/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(165953/250000)⟩, ⟨areaIndex (0,6,8),true,(27157/250000)⟩, ⟨areaIndex (3,4,7),true,(101693/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(62267/500000)⟩, ⟨areaIndex (1,6,9),true,(31441/250000)⟩, ⟨areaIndex (0,4,7),true,(57843/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[15, 110, 102],⟨areaIndex (1,2,3),true,(21691/62500)⟩⟩, .regular ⟨.polynomial 38,[88, 19, 85],⟨areaIndex (3,5,7),true,(341231/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[137, 108, 133, 17, 18],⟨areaIndex (1,2,6),true,(11631/125000)⟩⟩, .regular ⟨.polynomial 6,[111, 16, 5, 109, 17],⟨areaIndex (1,6,9),true,(15911/125000)⟩⟩,
   .regular ⟨.polynomial 8,[116, 86, 6, 91, 65],⟨areaIndex (1,5,8),true,(83287/500000)⟩⟩, .regular ⟨.polynomial 11,[5, 88, 122, 7, 75],⟨areaIndex (1,7,9),true,(159541/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[5, 126, 109, 137, 118, 132, 74],⟨areaIndex (0,3,6),true,(56281/250000)⟩⟩, .regular ⟨.polynomial 14,[35, 138, 9, 133, 121, 127, 75],⟨areaIndex (0,6,9),true,(140509/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[91, 142, 125, 120, 40, 118, 75],⟨areaIndex (0,5,7),true,(107743/500000)⟩⟩, .regular ⟨.polynomial 18,[31, 121, 92, 120, 32, 119, 76],⟨areaIndex (5,6,7),true,(184583/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[142, 19, 12, 136, 42, 7, 85],⟨areaIndex (2,5,6),true,(196317/1000000)⟩⟩, .regular ⟨.polynomial 21,[6, 103, 93, 26, 13, 104, 74],⟨areaIndex (2,5,7),true,(3169/25000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(3169/25000)⟩, ⟨areaIndex (2,5,6),true,(196317/1000000)⟩, ⟨areaIndex (5,6,7),true,(184583/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(107743/500000)⟩, ⟨areaIndex (0,6,9),true,(140509/1000000)⟩, ⟨areaIndex (0,3,6),true,(56281/250000)⟩,
   ⟨areaIndex (1,7,9),true,(159541/1000000)⟩, ⟨areaIndex (1,5,8),true,(83287/500000)⟩, ⟨areaIndex (1,6,9),true,(15911/125000)⟩,
   ⟨areaIndex (1,2,6),true,(11631/125000)⟩, ⟨areaIndex (3,5,7),true,(341231/1000000)⟩, ⟨areaIndex (1,2,3),true,(21691/62500)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 22,[146, 96, 122, 130, 13, 99, 77],⟨areaIndex (0,3,7),true,(224323/1000000)⟩⟩, .regular ⟨.polynomial 40,[144, 139, 10],⟨areaIndex (0,1,2),true,(34881/125000)⟩⟩,
   .regular ⟨.polynomial 24,[145, 6, 10],⟨areaIndex (0,1,9),true,(360797/1000000)⟩⟩, .regular ⟨.polynomial 25,[2, 132, 35],⟨areaIndex (0,3,9),true,(444153/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 133, 99],⟨areaIndex (0,5,9),true,(200743/500000)⟩⟩, .regular ⟨.polynomial 27,[14, 125, 6],⟨areaIndex (1,2,5),true,(76473/200000)⟩⟩,
   .regular ⟨.polynomial 28,[126, 124, 8],⟨areaIndex (1,5,7),true,(370583/1000000)⟩⟩, .regular ⟨.polynomial 30,[7, 111, 102],⟨areaIndex (2,5,9),true,(7819/25000)⟩⟩,
   .support 32 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [21, 99] ⟨areaIndex (0,2,7),true,(85337/500000)⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[100, 18, 147, 152, 12, 2, 9],⟨areaIndex (5,6,7),true,(39537/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[101, 19, 148, 153, 139, 16, 114],⟨areaIndex (6,7,9),true,(107189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[39, 129, 28, 154, 9, 38],⟨areaIndex (1,2,6),true,(46529/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(46529/500000)⟩, ⟨areaIndex (6,7,9),true,(107189/1000000)⟩, ⟨areaIndex (5,6,7),true,(39537/200000)⟩,
   ⟨areaIndex (0,2,7),true,(85337/500000)⟩, ⟨areaIndex (2,5,9),true,(7819/25000)⟩, ⟨areaIndex (1,5,7),true,(370583/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(76473/200000)⟩, ⟨areaIndex (0,5,9),true,(200743/500000)⟩, ⟨areaIndex (0,3,9),true,(444153/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(360797/1000000)⟩, ⟨areaIndex (0,1,2),true,(34881/125000)⟩, ⟨areaIndex (0,3,7),true,(224323/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[97, 122, 35, 3, 8, 124, 112],⟨areaIndex (3,7,9),true,(813/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[96, 111, 143, 146, 12, 33, 23],⟨areaIndex (3,7,8),true,(163653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[96, 109, 143, 17, 12, 8, 140],⟨areaIndex (1,2,7),true,(20579/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[97, 110, 144, 18, 12, 29],⟨areaIndex (1,7,9),true,(1003/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[42, 6, 134, 136, 30, 0],⟨areaIndex (1,6,9),true,(25641/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[43, 7, 135, 137, 143, 9, 121],⟨areaIndex (2,6,9),true,(6279/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[33, 4, 123, 132, 156, 23, 34],⟨areaIndex (0,6,7),true,(113693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[43, 115, 5, 118, 24, 151, 0],⟨areaIndex (0,6,8),true,(7177/62500)⟩⟩,
   .regular ⟨.polynomial 34,[138, 9],⟨areaIndex (1,5,9),true,(707039/1000000)⟩⟩, .regular ⟨.polynomial 41,[164, 159, 9],⟨areaIndex (0,1,2),true,(139529/500000)⟩⟩,
   .regular ⟨.polynomial 35,[165, 3, 140],⟨areaIndex (0,1,7),true,(299693/1000000)⟩⟩, .regular ⟨.polynomial 36,[166, 27, 6],⟨areaIndex (0,1,9),true,(180857/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(180857/500000)⟩, ⟨areaIndex (0,1,7),true,(299693/1000000)⟩, ⟨areaIndex (0,1,2),true,(139529/500000)⟩,
   ⟨areaIndex (1,5,9),true,(707039/1000000)⟩, ⟨areaIndex (0,6,8),true,(7177/62500)⟩, ⟨areaIndex (0,6,7),true,(113693/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(6279/50000)⟩, ⟨areaIndex (1,6,9),true,(25641/200000)⟩, ⟨areaIndex (1,7,9),true,(1003/6250)⟩,
   ⟨areaIndex (1,2,7),true,(20579/125000)⟩, ⟨areaIndex (3,7,8),true,(163653/1000000)⟩, ⟨areaIndex (3,7,9),true,(813/6250)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 37,[9, 146, 138],⟨areaIndex (1,2,3),true,(43829/125000)⟩⟩, .regular ⟨.polynomial 42,[145, 143, 15],⟨areaIndex (1,5,7),true,(76737/200000)⟩⟩,
   .regular ⟨.polynomial 38,[125, 12, 122],⟨areaIndex (3,5,7),true,(349653/1000000)⟩⟩, .regular ⟨.polynomial 39,[5, 145, 170, 12, 55],⟨areaIndex (1,2,6),true,(93817/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[148, 12, 7, 146, 54],⟨areaIndex (1,6,9),true,(64307/500000)⟩⟩, .regular ⟨.polynomial 8,[153, 123, 8, 128, 102],⟨areaIndex (1,5,8),true,(10431/62500)⟩⟩,
   .regular ⟨.polynomial 11,[6, 125, 159, 9, 112],⟨areaIndex (1,7,9),true,(80517/500000)⟩⟩, .regular ⟨.polynomial 13,[6, 163, 146, 174, 155, 169, 111],⟨areaIndex (0,3,6),true,(225579/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[24, 175, 11, 170, 158, 164, 112],⟨areaIndex (0,6,9),true,(141759/1000000)⟩⟩, .regular ⟨.polynomial 16,[128, 179, 162, 157, 28, 155, 112],⟨areaIndex (0,5,7),true,(43509/200000)⟩⟩,
   .regular ⟨.polynomial 20,[178, 16, 13, 172, 29, 6, 121],⟨areaIndex (2,5,6),true,(49959/250000)⟩⟩, .regular ⟨.polynomial 21,[5, 139, 129, 20, 14, 140, 110],⟨areaIndex (2,5,7),true,(63789/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(63789/500000)⟩, ⟨areaIndex (2,5,6),true,(49959/250000)⟩, ⟨areaIndex (0,5,7),true,(43509/200000)⟩,
   ⟨areaIndex (0,6,9),true,(141759/1000000)⟩, ⟨areaIndex (0,3,6),true,(225579/1000000)⟩, ⟨areaIndex (1,7,9),true,(80517/500000)⟩,
   ⟨areaIndex (1,5,8),true,(10431/62500)⟩, ⟨areaIndex (1,6,9),true,(64307/500000)⟩, ⟨areaIndex (1,2,6),true,(93817/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(349653/1000000)⟩, ⟨areaIndex (1,5,7),true,(76737/200000)⟩, ⟨areaIndex (1,2,3),true,(43829/125000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 22,[182, 132, 158, 166, 13, 135, 113],⟨areaIndex (0,3,7),true,(224929/1000000)⟩⟩, .regular ⟨.polynomial 40,[180, 175, 9],⟨areaIndex (0,1,2),true,(279817/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[181, 5, 9],⟨areaIndex (0,1,9),true,(363373/1000000)⟩⟩, .regular ⟨.polynomial 25,[2, 168, 26],⟨areaIndex (0,3,9),true,(448009/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 169, 135],⟨areaIndex (0,5,9),true,(80709/200000)⟩⟩, .regular ⟨.polynomial 27,[13, 161, 6],⟨areaIndex (1,2,5),true,(386653/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 146, 137],⟨areaIndex (2,5,9),true,(156789/500000)⟩⟩, .support 32 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [20, 134] ⟨areaIndex (0,2,7),true,(171931/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[135, 16, 182, 187, 10, 18, 8],⟨areaIndex (5,6,7),true,(100773/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[136, 17, 183, 188, 174, 14, 149],⟨areaIndex (6,7,9),true,(26877/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[74, 164, 27, 189, 8, 31],⟨areaIndex (1,2,6),true,(93977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[132, 157, 70, 3, 7, 159, 147],⟨areaIndex (3,7,9),true,(130487/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(130487/1000000)⟩, ⟨areaIndex (1,2,6),true,(93977/1000000)⟩, ⟨areaIndex (6,7,9),true,(26877/250000)⟩,
   ⟨areaIndex (5,6,7),true,(100773/500000)⟩, ⟨areaIndex (0,2,7),true,(171931/1000000)⟩, ⟨areaIndex (2,5,9),true,(156789/500000)⟩,
   ⟨areaIndex (1,2,5),true,(386653/1000000)⟩, ⟨areaIndex (0,5,9),true,(80709/200000)⟩, ⟨areaIndex (0,3,9),true,(448009/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(363373/1000000)⟩, ⟨areaIndex (0,1,2),true,(279817/1000000)⟩, ⟨areaIndex (0,3,7),true,(224929/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[131, 146, 178, 181, 11, 68, 21],⟨areaIndex (3,7,8),true,(82599/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[131, 144, 178, 15, 11, 7, 175],⟨areaIndex (1,2,7),true,(82697/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[132, 145, 179, 16, 11, 29],⟨areaIndex (1,7,9),true,(40321/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[77, 6, 169, 171, 30, 0],⟨areaIndex (1,6,9),true,(128733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[78, 7, 170, 172, 178, 9, 156],⟨areaIndex (2,6,9),true,(125701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[68, 4, 158, 167, 191, 21, 33],⟨areaIndex (0,6,7),true,(56983/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[78, 150, 5, 153, 22, 186, 0],⟨areaIndex (0,6,8),true,(14367/125000)⟩⟩, .regular ⟨.polynomial 34,[173, 9],⟨areaIndex (1,5,9),true,(353679/500000)⟩⟩,
   .regular ⟨.polynomial 41,[199, 194, 9],⟨areaIndex (0,1,2),true,(279977/1000000)⟩⟩, .regular ⟨.polynomial 35,[200, 3, 175],⟨areaIndex (0,1,7),true,(149983/500000)⟩⟩,
   .regular ⟨.polynomial 36,[201, 25, 6],⟨areaIndex (0,1,9),true,(90873/250000)⟩⟩, .regular ⟨.polynomial 37,[9, 181, 173],⟨areaIndex (1,2,3),true,(175697/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(175697/500000)⟩, ⟨areaIndex (0,1,9),true,(90873/250000)⟩, ⟨areaIndex (0,1,7),true,(149983/500000)⟩,
   ⟨areaIndex (0,1,2),true,(279977/1000000)⟩, ⟨areaIndex (1,5,9),true,(353679/500000)⟩, ⟨areaIndex (0,6,8),true,(14367/125000)⟩,
   ⟨areaIndex (0,6,7),true,(56983/500000)⟩, ⟨areaIndex (2,6,9),true,(125701/1000000)⟩, ⟨areaIndex (1,6,9),true,(128733/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(40321/250000)⟩, ⟨areaIndex (1,2,7),true,(82697/500000)⟩, ⟨areaIndex (3,7,8),true,(82599/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 42,[180, 178, 15],⟨areaIndex (1,5,7),true,(193773/500000)⟩⟩, .regular ⟨.polynomial 38,[160, 12, 157],⟨areaIndex (3,5,7),true,(175599/500000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 180, 205, 12, 90],⟨areaIndex (1,2,6),true,(23543/250000)⟩⟩, .regular ⟨.polynomial 6,[183, 12, 7, 181, 89],⟨areaIndex (1,6,9),true,(128781/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[188, 158, 8, 163, 137],⟨areaIndex (1,5,8),true,(166933/1000000)⟩⟩, .regular ⟨.polynomial 11,[6, 160, 194, 9, 147],⟨areaIndex (1,7,9),true,(3227/20000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 198, 181, 209, 190, 204, 146],⟨areaIndex (0,3,6),true,(225677/1000000)⟩⟩, .regular ⟨.polynomial 14,[24, 210, 11, 205, 193, 199, 147],⟨areaIndex (0,6,9),true,(8869/62500)⟩⟩,
   .regular ⟨.polynomial 16,[163, 214, 197, 192, 27, 190, 147],⟨areaIndex (0,5,7),true,(108917/500000)⟩⟩, .regular ⟨.polynomial 20,[213, 16, 13, 207, 28, 6, 156],⟨areaIndex (2,5,6),true,(200491/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[5, 174, 164, 20, 14, 175, 145],⟨areaIndex (2,5,7),true,(25543/200000)⟩⟩, .regular ⟨.polynomial 22,[217, 167, 193, 201, 13, 170, 148],⟨areaIndex (0,3,7),true,(56251/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(56251/250000)⟩, ⟨areaIndex (2,5,7),true,(25543/200000)⟩, ⟨areaIndex (2,5,6),true,(200491/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(108917/500000)⟩, ⟨areaIndex (0,6,9),true,(8869/62500)⟩, ⟨areaIndex (0,3,6),true,(225677/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(3227/20000)⟩, ⟨areaIndex (1,5,8),true,(166933/1000000)⟩, ⟨areaIndex (1,6,9),true,(128781/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(23543/250000)⟩, ⟨areaIndex (3,5,7),true,(175599/500000)⟩, ⟨areaIndex (1,5,7),true,(193773/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 40,[215, 210, 9],⟨areaIndex (0,1,2),true,(70043/250000)⟩⟩, .regular ⟨.polynomial 24,[216, 5, 9],⟨areaIndex (0,1,9),true,(72737/200000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 203, 26],⟨areaIndex (0,3,9),true,(448491/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 204, 170],⟨areaIndex (0,5,9),true,(201917/500000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 196, 6],⟨areaIndex (1,2,5),true,(387663/1000000)⟩⟩, .regular ⟨.polynomial 30,[6, 181, 172],⟨areaIndex (2,5,9),true,(62743/200000)⟩⟩,
   .support 32 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [20, 169] ⟨areaIndex (0,2,7),true,(21511/125000)⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[170, 16, 217, 222, 10, 18, 8],⟨areaIndex (5,6,7),true,(202583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[171, 17, 218, 223, 209, 14, 184],⟨areaIndex (6,7,9),true,(4303/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[109, 199, 27, 224, 8, 31],⟨areaIndex (1,2,6),true,(94213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[167, 192, 105, 3, 7, 194, 182],⟨areaIndex (3,7,9),true,(65269/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[166, 181, 213, 216, 11, 103, 21],⟨areaIndex (3,7,8),true,(6619/40000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(6619/40000)⟩, ⟨areaIndex (3,7,9),true,(65269/500000)⟩, ⟨areaIndex (1,2,6),true,(94213/1000000)⟩,
   ⟨areaIndex (6,7,9),true,(4303/40000)⟩, ⟨areaIndex (5,6,7),true,(202583/1000000)⟩, ⟨areaIndex (0,2,7),true,(21511/125000)⟩,
   ⟨areaIndex (2,5,9),true,(62743/200000)⟩, ⟨areaIndex (1,2,5),true,(387663/1000000)⟩, ⟨areaIndex (0,5,9),true,(201917/500000)⟩,
   ⟨areaIndex (0,3,9),true,(448491/1000000)⟩, ⟨areaIndex (0,1,9),true,(72737/200000)⟩, ⟨areaIndex (0,1,2),true,(70043/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[166, 179, 213, 15, 11, 7, 210],⟨areaIndex (1,2,7),true,(207/1250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[167, 180, 214, 16, 11, 29],⟨areaIndex (1,7,9),true,(161379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[112, 6, 204, 206, 30, 0],⟨areaIndex (1,6,9),true,(25759/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[113, 7, 205, 207, 213, 9, 191],⟨areaIndex (2,6,9),true,(62861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[103, 4, 193, 202, 226, 21, 33],⟨areaIndex (0,6,7),true,(113993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[113, 185, 5, 188, 22, 221, 0],⟨areaIndex (0,6,8),true,(57477/500000)⟩⟩,
   .regular ⟨.polynomial 34,[208, 9],⟨areaIndex (1,5,9),true,(28297/40000)⟩⟩, .regular ⟨.polynomial 41,[234, 229, 9],⟨areaIndex (0,1,2),true,(280213/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[235, 3, 210],⟨areaIndex (0,1,7),true,(299993/1000000)⟩⟩, .regular ⟨.polynomial 36,[236, 25, 6],⟨areaIndex (0,1,9),true,(363699/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 216, 208],⟨areaIndex (1,2,3),true,(879/2500)⟩⟩, .regular ⟨.polynomial 42,[215, 213, 15],⟨areaIndex (1,5,7),true,(388583/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(388583/1000000)⟩, ⟨areaIndex (1,2,3),true,(879/2500)⟩, ⟨areaIndex (0,1,9),true,(363699/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(299993/1000000)⟩, ⟨areaIndex (0,1,2),true,(280213/1000000)⟩, ⟨areaIndex (1,5,9),true,(28297/40000)⟩,
   ⟨areaIndex (0,6,8),true,(57477/500000)⟩, ⟨areaIndex (0,6,7),true,(113993/1000000)⟩, ⟨areaIndex (2,6,9),true,(62861/500000)⟩,
   ⟨areaIndex (1,6,9),true,(25759/200000)⟩, ⟨areaIndex (1,7,9),true,(161379/1000000)⟩, ⟨areaIndex (1,2,7),true,(207/1250)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 38,[195, 12, 192],⟨areaIndex (3,5,7),true,(14059/40000)⟩⟩, .regular ⟨.polynomial 39,[5, 215, 240, 12, 125],⟨areaIndex (1,2,6),true,(18853/200000)⟩⟩,
   .regular ⟨.polynomial 6,[218, 12, 7, 216, 124],⟨areaIndex (1,6,9),true,(25761/200000)⟩⟩, .regular ⟨.polynomial 8,[223, 193, 8, 198, 172],⟨areaIndex (1,5,8),true,(166941/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[6, 195, 229, 9, 182],⟨areaIndex (1,7,9),true,(161391/1000000)⟩⟩, .regular ⟨.polynomial 13,[6, 233, 216, 244, 225, 239, 181],⟨areaIndex (0,3,6),true,(225703/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[24, 245, 11, 240, 228, 234, 182],⟨areaIndex (0,6,9),true,(14193/100000)⟩⟩, .regular ⟨.polynomial 16,[198, 249, 232, 227, 27, 225, 182],⟨areaIndex (0,5,7),true,(1743/8000)⟩⟩,
   .regular ⟨.polynomial 20,[248, 16, 13, 242, 28, 6, 191],⟨areaIndex (2,5,6),true,(100309/500000)⟩⟩, .regular ⟨.polynomial 21,[5, 209, 199, 20, 14, 210, 180],⟨areaIndex (2,5,7),true,(511/4000)⟩⟩,
   .regular ⟨.polynomial 22,[252, 202, 228, 236, 13, 205, 183],⟨areaIndex (0,3,7),true,(225011/1000000)⟩⟩, .regular ⟨.polynomial 40,[250, 245, 9],⟨areaIndex (0,1,2),true,(56053/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(56053/200000)⟩, ⟨areaIndex (0,3,7),true,(225011/1000000)⟩, ⟨areaIndex (2,5,7),true,(511/4000)⟩,
   ⟨areaIndex (2,5,6),true,(100309/500000)⟩, ⟨areaIndex (0,5,7),true,(1743/8000)⟩, ⟨areaIndex (0,6,9),true,(14193/100000)⟩,
   ⟨areaIndex (0,3,6),true,(225703/1000000)⟩, ⟨areaIndex (1,7,9),true,(161391/1000000)⟩, ⟨areaIndex (1,5,8),true,(166941/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(25761/200000)⟩, ⟨areaIndex (1,2,6),true,(18853/200000)⟩, ⟨areaIndex (3,5,7),true,(14059/40000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 24,[251, 5, 9],⟨areaIndex (0,1,9),true,(72747/200000)⟩⟩, .regular ⟨.polynomial 25,[2, 238, 26],⟨areaIndex (0,3,9),true,(448549/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 239, 205],⟨areaIndex (0,5,9),true,(3231/8000)⟩⟩, .regular ⟨.polynomial 27,[13, 231, 6],⟨areaIndex (1,2,5),true,(387883/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 216, 207],⟨areaIndex (2,5,9),true,(251/800)⟩⟩, .support 32 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [20, 204] ⟨areaIndex (0,2,7),true,(172103/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[205, 16, 252, 257, 10, 18, 8],⟨areaIndex (5,6,7),true,(50713/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[206, 17, 253, 258, 244, 14, 219],⟨areaIndex (6,7,9),true,(1681/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[144, 234, 27, 259, 8, 31],⟨areaIndex (1,2,6),true,(23569/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[202, 227, 140, 3, 7, 229, 217],⟨areaIndex (3,7,9),true,(8159/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[201, 216, 248, 251, 11, 138, 21],⟨areaIndex (3,7,8),true,(41381/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[201, 214, 248, 15, 11, 7, 245],⟨areaIndex (1,2,7),true,(165647/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(165647/1000000)⟩, ⟨areaIndex (3,7,8),true,(41381/250000)⟩, ⟨areaIndex (3,7,9),true,(8159/62500)⟩,
   ⟨areaIndex (1,2,6),true,(23569/250000)⟩, ⟨areaIndex (6,7,9),true,(1681/15625)⟩, ⟨areaIndex (5,6,7),true,(50713/250000)⟩,
   ⟨areaIndex (0,2,7),true,(172103/1000000)⟩, ⟨areaIndex (2,5,9),true,(251/800)⟩, ⟨areaIndex (1,2,5),true,(387883/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(3231/8000)⟩, ⟨areaIndex (0,3,9),true,(448549/1000000)⟩, ⟨areaIndex (0,1,9),true,(72747/200000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[202, 215, 249, 16, 11, 29],⟨areaIndex (1,7,9),true,(161397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[147, 6, 239, 241, 30, 0],⟨areaIndex (1,6,9),true,(128807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[148, 7, 240, 242, 248, 9, 226],⟨areaIndex (2,6,9),true,(125727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[138, 4, 228, 237, 261, 21, 33],⟨areaIndex (0,6,7),true,(113999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[148, 220, 5, 223, 22, 256, 0],⟨areaIndex (0,6,8),true,(57479/500000)⟩⟩, .regular ⟨.polynomial 34,[243, 9],⟨areaIndex (1,5,9),true,(353717/500000)⟩⟩,
   .regular ⟨.polynomial 41,[269, 264, 9],⟨areaIndex (0,1,2),true,(70069/250000)⟩⟩, .regular ⟨.polynomial 35,[270, 3, 245],⟨areaIndex (0,1,7),true,(299999/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[271, 25, 6],⟨areaIndex (0,1,9),true,(363737/1000000)⟩⟩, .regular ⟨.polynomial 37,[9, 251, 243],⟨areaIndex (1,2,3),true,(351647/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[250, 248, 15],⟨areaIndex (1,5,7),true,(97213/250000)⟩⟩, .regular ⟨.polynomial 38,[230, 12, 227],⟨areaIndex (3,5,7),true,(87881/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(87881/250000)⟩, ⟨areaIndex (1,5,7),true,(97213/250000)⟩, ⟨areaIndex (1,2,3),true,(351647/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(363737/1000000)⟩, ⟨areaIndex (0,1,7),true,(299999/1000000)⟩, ⟨areaIndex (0,1,2),true,(70069/250000)⟩,
   ⟨areaIndex (1,5,9),true,(353717/500000)⟩, ⟨areaIndex (0,6,8),true,(57479/500000)⟩, ⟨areaIndex (0,6,7),true,(113999/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(125727/1000000)⟩, ⟨areaIndex (1,6,9),true,(128807/1000000)⟩, ⟨areaIndex (1,7,9),true,(161397/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 39,[5, 250, 275, 12, 160],⟨areaIndex (1,2,6),true,(94289/1000000)⟩⟩, .regular ⟨.polynomial 6,[253, 12, 7, 251, 159],⟨areaIndex (1,6,9),true,(128809/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[258, 228, 8, 233, 207],⟨areaIndex (1,5,8),true,(83471/500000)⟩⟩, .regular ⟨.polynomial 11,[6, 230, 264, 9, 217],⟨areaIndex (1,7,9),true,(80699/500000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 268, 251, 279, 260, 274, 216],⟨areaIndex (0,3,6),true,(225709/1000000)⟩⟩, .regular ⟨.polynomial 14,[24, 280, 11, 275, 263, 269, 217],⟨areaIndex (0,6,9),true,(8871/62500)⟩⟩,
   .regular ⟨.polynomial 16,[233, 284, 267, 262, 27, 260, 217],⟨areaIndex (0,5,7),true,(217881/1000000)⟩⟩, .regular ⟨.polynomial 20,[283, 16, 13, 277, 28, 6, 226],⟨areaIndex (2,5,6),true,(50161/250000)⟩⟩,
   .regular ⟨.polynomial 21,[5, 244, 234, 20, 14, 245, 215],⟨areaIndex (2,5,7),true,(127757/1000000)⟩⟩, .regular ⟨.polynomial 22,[287, 237, 263, 271, 13, 240, 218],⟨areaIndex (0,3,7),true,(225013/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[285, 280, 9],⟨areaIndex (0,1,2),true,(280289/1000000)⟩⟩, .regular ⟨.polynomial 24,[286, 5, 9],⟨areaIndex (0,1,9),true,(72749/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(72749/200000)⟩, ⟨areaIndex (0,1,2),true,(280289/1000000)⟩, ⟨areaIndex (0,3,7),true,(225013/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(127757/1000000)⟩, ⟨areaIndex (2,5,6),true,(50161/250000)⟩, ⟨areaIndex (0,5,7),true,(217881/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(8871/62500)⟩, ⟨areaIndex (0,3,6),true,(225709/1000000)⟩, ⟨areaIndex (1,7,9),true,(80699/500000)⟩,
   ⟨areaIndex (1,5,8),true,(83471/500000)⟩, ⟨areaIndex (1,6,9),true,(128809/1000000)⟩, ⟨areaIndex (1,2,6),true,(94289/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 25,[2, 273, 26],⟨areaIndex (0,3,9),true,(448557/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 274, 240],⟨areaIndex (0,5,9),true,(403881/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 266, 6],⟨areaIndex (1,2,5),true,(387933/1000000)⟩⟩, .regular ⟨.polynomial 30,[6, 251, 242],⟨areaIndex (2,5,9),true,(313757/1000000)⟩⟩,
   .support 32 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [20, 239] ⟨areaIndex (0,2,7),true,(172107/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[240, 16, 287, 292, 10, 18, 8],⟨areaIndex (5,6,7),true,(5073/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[241, 17, 288, 293, 279, 14, 254],⟨areaIndex (6,7,9),true,(21517/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[179, 269, 27, 294, 8, 31],⟨areaIndex (1,2,6),true,(94291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[237, 262, 175, 3, 7, 264, 252],⟨areaIndex (3,7,9),true,(26109/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[236, 251, 283, 286, 11, 173, 21],⟨areaIndex (3,7,8),true,(41383/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[236, 249, 283, 15, 11, 7, 280],⟨areaIndex (1,2,7),true,(82829/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[237, 250, 284, 16, 11, 29],⟨areaIndex (1,7,9),true,(807/5000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(807/5000)⟩, ⟨areaIndex (1,2,7),true,(82829/500000)⟩, ⟨areaIndex (3,7,8),true,(41383/250000)⟩,
   ⟨areaIndex (3,7,9),true,(26109/200000)⟩, ⟨areaIndex (1,2,6),true,(94291/1000000)⟩, ⟨areaIndex (6,7,9),true,(21517/200000)⟩,
   ⟨areaIndex (5,6,7),true,(5073/25000)⟩, ⟨areaIndex (0,2,7),true,(172107/1000000)⟩, ⟨areaIndex (2,5,9),true,(313757/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(387933/1000000)⟩, ⟨areaIndex (0,5,9),true,(403881/1000000)⟩, ⟨areaIndex (0,3,9),true,(448557/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[182, 6, 274, 276, 282, 8, 260],⟨areaIndex (2,6,9),true,(3929/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[172, 3, 262, 271, 295, 20, 32],⟨areaIndex (0,6,7),true,(57/500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[182, 254, 4, 257, 21, 290, 0],⟨areaIndex (0,6,8),true,(114959/1000000)⟩⟩, .regular ⟨.polynomial 34,[277, 8],⟨areaIndex (1,5,9),true,(141487/200000)⟩⟩,
   .regular ⟨.polynomial 41,[303, 298, 8],⟨areaIndex (0,1,2),true,(280291/1000000)⟩⟩, .regular ⟨.polynomial 37,[6, 283, 275],⟨areaIndex (1,2,3),true,(175829/500000)⟩⟩,
   .regular ⟨.polynomial 43,[284, 6, 9],⟨areaIndex (1,3,9),true,(76989/200000)⟩⟩, .regular ⟨.polynomial 38,[262, 9, 259],⟨areaIndex (3,5,7),true,(87883/250000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 282, 307, 9, 192],⟨areaIndex (1,2,6),true,(47147/500000)⟩⟩, .regular ⟨.polynomial 13,[3, 297, 280, 308, 289, 303, 245],⟨areaIndex (0,3,6),true,(22571/100000)⟩⟩,
   .regular ⟨.polynomial 16,[261, 312, 295, 290, 20, 288, 245],⟨areaIndex (0,5,7),true,(108941/500000)⟩⟩, .regular ⟨.polynomial 20,[311, 10, 7, 305, 21, 2, 254],⟨areaIndex (2,5,6),true,(200649/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,6),true,(200649/1000000)⟩, ⟨areaIndex (0,5,7),true,(108941/500000)⟩, ⟨areaIndex (0,3,6),true,(22571/100000)⟩,
   ⟨areaIndex (1,2,6),true,(47147/500000)⟩, ⟨areaIndex (3,5,7),true,(87883/250000)⟩, ⟨areaIndex (1,3,9),true,(76989/200000)⟩,
   ⟨areaIndex (1,2,3),true,(175829/500000)⟩, ⟨areaIndex (0,1,2),true,(280291/1000000)⟩, ⟨areaIndex (1,5,9),true,(141487/200000)⟩,
   ⟨areaIndex (0,6,8),true,(114959/1000000)⟩, ⟨areaIndex (0,6,7),true,(57/500)⟩, ⟨areaIndex (2,6,9),true,(3929/31250)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 40,[311, 306, 3],⟨areaIndex (0,1,2),true,(140147/500000)⟩⟩, .regular ⟨.polynomial 26,[2, 298, 264],⟨areaIndex (0,5,9),true,(201941/500000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 290, 2],⟨areaIndex (1,2,5),true,(387943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[262, 6, 309, 314, 300, 15, 275],⟨areaIndex (6,7,9),true,(53793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[200, 290, 14, 315, 3, 17],⟨areaIndex (1,2,6),true,(18859/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[256, 271, 303, 306, 31, 193, 9],⟨areaIndex (3,7,8),true,(82767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[256, 269, 303, 7, 5, 3, 300],⟨areaIndex (1,2,7),true,(165661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[190, 1, 280, 289, 313, 9, 16],⟨areaIndex (0,6,7),true,(114001/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[319, 314, 3],⟨areaIndex (0,1,2),true,(56059/200000)⟩⟩, .regular ⟨.polynomial 35,[320, 1, 295],⟨areaIndex (0,1,7),true,(300001/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[1, 296, 321, 3, 206],⟨areaIndex (1,2,6),true,(11787/125000)⟩⟩, .regular ⟨.polynomial 40,[322, 317, 0],⟨areaIndex (0,1,2),true,(35037/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(35037/125000)⟩, ⟨areaIndex (1,2,6),true,(11787/125000)⟩, ⟨areaIndex (0,1,7),true,(300001/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(56059/200000)⟩, ⟨areaIndex (0,6,7),true,(114001/1000000)⟩, ⟨areaIndex (1,2,7),true,(165661/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(82767/500000)⟩, ⟨areaIndex (1,2,6),true,(18859/200000)⟩, ⟨areaIndex (6,7,9),true,(53793/500000)⟩,
   ⟨areaIndex (1,2,5),true,(387943/1000000)⟩, ⟨areaIndex (0,5,9),true,(201941/500000)⟩, ⟨areaIndex (0,1,2),true,(140147/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(35037/125000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(300001/1000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(201941/500000)⟩,
   ⟨areaIndex (1,2,6),true,(11787/125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(76989/200000)⟩, ⟨areaIndex (1,5,8),true,(83471/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(325477/500000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(53793/500000)⟩]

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
  have hsub : exported.all (state20.contains) = true := by decide +kernel
  intro e he
  exact hb21 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhlmStage1
