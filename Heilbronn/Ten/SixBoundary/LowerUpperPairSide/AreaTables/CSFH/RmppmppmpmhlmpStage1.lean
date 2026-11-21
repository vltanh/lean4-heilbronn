module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmHLmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhlmpStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((48111/125000),(74441/125000)), ((151189/1000000),(201211/500000)), ((347/500),(440351/500000)), ((39909/62500),(907/1000)), ((347/500),(440351/500000)), ((9867/12500),(1)), ((220887/1000000),(472317/1000000)), ((129919/1000000),(42571/125000)), ((515769/1000000),(393851/500000)), ((266391/1000000),(17831/31250)), ((159359/1000000),(70551/200000)), ((649657/1000000),(446093/500000)), ((419767/500000),(1)), ((63739/500000),(222643/500000))]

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
   Bracket.fact (0,6,7) true, Bracket.fact (0,6,8) true, Bracket.fact (0,6,9) true,
   Bracket.fact (2,4,6) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false, Bracket.fact (4,6,8) false,
   Bracket.fact (4,6,9) true, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (5,6,9) true, Bracket.fact (6,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (6,7,9) false, Bracket.fact (1,5,6) false, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(198390200291/250000000000)⟩, ⟨areaIndex (4,5,7),false,(323045456759/500000000000)⟩, ⟨areaIndex (3,5,9),false,(397222669/500000000)⟩,
   ⟨areaIndex (2,4,5),false,(440351/500000)⟩, ⟨areaIndex (2,3,5),false,(467729/500000)⟩, ⟨areaIndex (1,8,9),false,(378127897793/500000000000)⟩,
   ⟨areaIndex (1,5,9),false,(458066672527/500000000000)⟩, ⟨areaIndex (1,5,8),false,(168227354577/500000000000)⟩, ⟨areaIndex (1,4,5),false,(440351/500000)⟩,
   ⟨areaIndex (1,3,9),false,(330833424171/500000000000)⟩, ⟨areaIndex (1,3,5),false,(985939423/1000000000)⟩, ⟨areaIndex (1,2,8),false,(325430642709/500000000000)⟩,
   ⟨areaIndex (1,2,5),false,(729513/1000000)⟩, ⟨areaIndex (1,2,3),false,(661668291/1000000000)⟩, ⟨areaIndex (0,8,9),false,(11962013291/20000000000)⟩,
   ⟨areaIndex (0,5,9),false,(76889/125000)⟩, ⟨areaIndex (0,4,5),false,(33858148039/62500000000)⟩, ⟨areaIndex (0,3,9),false,(389761/500000)⟩,
   ⟨areaIndex (0,3,5),false,(76889/125000)⟩, ⟨areaIndex (0,2,4),false,(440351/500000)⟩, ⟨areaIndex (0,2,3),false,(27182562917/31250000000)⟩,
   ⟨areaIndex (0,1,9),false,(286406531131/500000000000)⟩, ⟨areaIndex (0,1,7),false,(58166068469/125000000000)⟩, ⟨areaIndex (0,1,5),false,(15470912579/62500000000)⟩,
   ⟨areaIndex (0,1,4),false,(2147659787/3125000000)⟩, ⟨areaIndex (0,1,3),false,(22527224537/31250000000)⟩, ⟨areaIndex (0,1,2),false,(54305677233/125000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(68249/200000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(207310084977/500000000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(59649/500000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(368615645827/1000000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(11385442557/15625000000)⟩, ⟨areaIndex (1,3,4),true,(4094451/25000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(12496567101/125000000000)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(3842645423/25000000000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(4067437083/31250000000)⟩,
   ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,8),true,(101365527133/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(45013805021/125000000000)⟩, ⟨areaIndex (0,1,3),true,(52904749623/125000000000)⟩,
   ⟨areaIndex (0,1,2),true,(279/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (198390200291/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (323045456759/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (397222669/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (440351/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (467729/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (378127897793/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (458066672527/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (168227354577/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (440351/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (330833424171/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (985939423/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (325430642709/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (729513/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (661668291/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (11962013291/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (76889/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (33858148039/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (389761/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (76889/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (440351/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (27182562917/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (286406531131/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (58166068469/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (15470912579/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (2147659787/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (22527224537/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (54305677233/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,8) true true
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (68249/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (207310084977/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (59649/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (368615645827/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (11385442557/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (4094451/25000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (12496567101/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (3842645423/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (4067437083/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (347/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (101365527133/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (45013805021/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (52904749623/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,4,5) 6

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,6⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,1,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨0,2,4,5,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨1,0,3,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨1,3,4,5,6⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨1,3,4,5,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨1,4,5,6,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨2,0,1,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨9,0,3,5,7⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 0 6 1 2 5 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 2 0 5 7 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 1 3 0 5 7 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 1 3 0 7 8 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 1 3 5 6 7 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 1 6 2 3 4 5

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 1 7 0 2 3 4

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 6 0 1 5 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 2 7 1 5 8 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 4 8 0 1 3 5

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 5 8 0 1 3 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,1,4,6)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,1,6,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (0,3,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,5,7,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,2,5,6)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,5,6,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,5,8,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (2,5,7,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (3,5,7,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def terms40 : SignedPoly := [((1),[(0,1,7),(0,1,2)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,2,7)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 7) (c := 9) (d := 2) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms41 : SignedPoly := [((1),[(0,1,4),(0,1,7)]), ((-1023/1000),[(0,1,4)]), ((-1023/1000),[(0,4,7)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 4) (c := 3) (d := 7) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(1,6,7)]), ((1),[(6,7,9)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .fan (0,1,4) 6

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (0,1,7) 6

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (0,1,9) 6

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,4,8) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (3,5,7) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨1,0,2,6,7⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨1,5,6,7,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,1,2,6)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (3,5,8,9)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (0,1,2) 6

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (0,3,9) 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (1,5,7) 6

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (1,8,9) 7

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (1,2,4) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (3,6,9) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[68, 66, 30],⟨areaIndex (0,5,9),true,(71493/250000)⟩⟩, .regular ⟨.polynomial 1,[9, 57, 56],⟨areaIndex (4,5,6),false,(347351/500000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 45, 35],⟨areaIndex (2,4,8),false,(347351/500000)⟩⟩, .regular ⟨.polynomial 3,[87, 75, 84, 79, 27],⟨areaIndex (0,2,5),true,(207177/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[86, 79, 84, 80, 30],⟨areaIndex (0,4,6),true,(225649/1000000)⟩⟩, .regular ⟨.polynomial 5,[86, 76, 84, 77, 29],⟨areaIndex (0,5,7),true,(8379/62500)⟩⟩,
   .regular ⟨.polynomial 6,[82, 73, 2, 76, 22],⟨areaIndex (0,2,8),true,(77353/500000)⟩⟩, .regular ⟨.polynomial 7,[91, 61, 88, 70, 28],⟨areaIndex (1,2,5),true,(113/320)⟩⟩,
   .regular ⟨.polynomial 8,[87, 67, 86, 68, 33],⟨areaIndex (1,7,8),true,(155743/1000000)⟩⟩, .regular ⟨.polynomial 9,[71, 64, 70, 65, 17],⟨areaIndex (1,3,6),true,(589/6250)⟩⟩,
   .regular ⟨.polynomial 10,[72, 64, 68, 67, 20],⟨areaIndex (1,4,9),true,(31167/100000)⟩⟩, .regular ⟨.polynomial 11,[67, 65, 0, 66, 19],⟨areaIndex (1,6,9),true,(26549/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(26549/250000)⟩, ⟨areaIndex (1,4,9),true,(31167/100000)⟩, ⟨areaIndex (1,3,6),true,(589/6250)⟩,
   ⟨areaIndex (1,7,8),true,(155743/1000000)⟩, ⟨areaIndex (1,2,5),true,(113/320)⟩, ⟨areaIndex (0,2,8),true,(77353/500000)⟩,
   ⟨areaIndex (0,5,7),true,(8379/62500)⟩, ⟨areaIndex (0,4,6),true,(225649/1000000)⟩, ⟨areaIndex (0,2,5),true,(207177/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(347351/500000)⟩, ⟨areaIndex (4,5,6),false,(347351/500000)⟩, ⟨areaIndex (0,5,9),true,(71493/250000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[96, 50, 5, 75, 23],⟨areaIndex (0,2,9),true,(70851/500000)⟩⟩, .regular ⟨.polynomial 13,[65, 55, 60, 59, 17],⟨areaIndex (2,4,9),true,(4183/40000)⟩⟩,
   .regular ⟨.polynomial 14,[60, 54, 59, 57, 11],⟨areaIndex (2,5,7),true,(21071/200000)⟩⟩, .regular ⟨.polynomial 15,[76, 44, 69, 49, 17],⟨areaIndex (1,5,8),true,(166541/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[77, 45, 70, 50, 23],⟨areaIndex (3,5,9),true,(196621/500000)⟩⟩, .regular ⟨.polynomial 16,[63, 48, 2, 50, 18],⟨areaIndex (2,5,8),true,(115061/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[77, 49, 9, 52, 25],⟨areaIndex (3,7,8),true,(72469/500000)⟩⟩, .regular ⟨.polynomial 18,[96, 49, 85, 73, 34],⟨areaIndex (1,7,9),true,(147109/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[93, 50, 86, 3, 35],⟨areaIndex (3,7,9),true,(101637/1000000)⟩⟩, .regular ⟨.polynomial 20,[63, 101, 75, 96, 84, 90, 33],⟨areaIndex (0,6,9),true,(16987/125000)⟩⟩,
   .regular ⟨.polynomial 21,[16, 85, 52, 106, 88, 14, 37],⟨areaIndex (1,2,7),true,(115841/1000000)⟩⟩, .regular ⟨.polynomial 22,[53, 106, 89, 84, 22, 83, 32],⟨areaIndex (0,5,7),true,(202099/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(202099/1000000)⟩, ⟨areaIndex (1,2,7),true,(115841/1000000)⟩, ⟨areaIndex (0,6,9),true,(16987/125000)⟩,
   ⟨areaIndex (3,7,9),true,(101637/1000000)⟩, ⟨areaIndex (1,7,9),true,(147109/1000000)⟩, ⟨areaIndex (3,7,8),true,(72469/500000)⟩,
   ⟨areaIndex (2,5,8),true,(115061/1000000)⟩, ⟨areaIndex (3,5,9),true,(196621/500000)⟩, ⟨areaIndex (1,5,8),true,(166541/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(21071/200000)⟩, ⟨areaIndex (2,4,9),true,(4183/40000)⟩, ⟨areaIndex (0,2,9),true,(70851/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[51, 107, 89, 84, 90, 83, 33],⟨areaIndex (0,7,8),true,(9407/62500)⟩⟩, .regular ⟨.polynomial 24,[53, 86, 55, 15, 57, 85, 34],⟨areaIndex (5,6,7),true,(154877/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[78, 81, 63, 90, 77, 82, 29],⟨areaIndex (1,3,6),true,(47851/500000)⟩⟩, .regular ⟨.polynomial 26,[79, 106, 101, 4, 103, 87, 47],⟨areaIndex (1,4,7),true,(64899/500000)⟩⟩,
   .regular ⟨.polynomial 27,[109, 69, 82, 103, 27, 92, 49],⟨areaIndex (2,5,6),true,(43551/250000)⟩⟩, .regular ⟨.polynomial 28,[13, 68, 58, 6, 83, 69, 34],⟨areaIndex (2,5,7),true,(120069/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[113, 63, 91, 100, 111, 66, 48],⟨areaIndex (1,4,8),true,(188219/1000000)⟩⟩, .regular ⟨.polynomial 30,[114, 62, 91, 98, 110, 65, 38],⟨areaIndex (0,3,7),true,(219813/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[112, 27, 88],⟨areaIndex (0,1,4),true,(411649/1000000)⟩⟩, .regular ⟨.polynomial 32,[113, 11, 21],⟨areaIndex (0,1,9),true,(83773/250000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 100, 13],⟨areaIndex (0,3,9),true,(8289/20000)⟩⟩, .regular ⟨.polynomial 34,[11, 101, 65],⟨areaIndex (0,5,9),true,(388099/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(388099/1000000)⟩, ⟨areaIndex (0,3,9),true,(8289/20000)⟩, ⟨areaIndex (0,1,9),true,(83773/250000)⟩,
   ⟨areaIndex (0,1,4),true,(411649/1000000)⟩, ⟨areaIndex (0,3,7),true,(219813/1000000)⟩, ⟨areaIndex (1,4,8),true,(188219/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(120069/1000000)⟩, ⟨areaIndex (2,5,6),true,(43551/250000)⟩, ⟨areaIndex (1,4,7),true,(64899/500000)⟩,
   ⟨areaIndex (1,3,6),true,(47851/500000)⟩, ⟨areaIndex (5,6,7),true,(154877/1000000)⟩, ⟨areaIndex (0,7,8),true,(9407/62500)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[100, 91, 7],⟨areaIndex (1,2,5),true,(90051/250000)⟩⟩, .regular ⟨.polynomial 36,[92, 90, 11],⟨areaIndex (1,5,7),true,(340877/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[45, 92, 67],⟨areaIndex (1,8,9),true,(90109/200000)⟩⟩, .regular ⟨.polynomial 38,[9, 78, 69],⟨areaIndex (2,5,9),true,(306069/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[74, 21, 71],⟨areaIndex (3,5,7),true,(165469/500000)⟩⟩, .support 40 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [120, 67] ⟨areaIndex (0,2,7),true,(80257/500000)⟩,
   .support 41 ⟨areaIndex (0,1,4), areaIndex (0,1,7), areaIndex (0,4,7), (1023/1000)⟩ [9, 64] ⟨areaIndex (0,4,7),true,(224403/1000000)⟩, .regular ⟨.polynomial 42,[80],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,0,4, true⟩,[70, 108, 119, 124, 11, 120],⟨areaIndex (0,4,6),true,(236681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,7, true⟩,[71, 109, 120, 125, 124, 3],⟨areaIndex (0,6,7),true,(18817/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,2,3, true⟩,[72, 110, 121, 126, 66, 59],⟨areaIndex (2,3,6),false,(159769/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,4,5, false⟩,[73, 111, 122, 127, 119, 104, 93],⟨areaIndex (4,5,6),true,(228337/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(228337/500000)⟩, ⟨areaIndex (2,3,6),false,(159769/250000)⟩, ⟨areaIndex (0,6,7),true,(18817/200000)⟩,
   ⟨areaIndex (0,4,6),true,(236681/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,4,7),true,(224403/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(80257/500000)⟩, ⟨areaIndex (3,5,7),true,(165469/500000)⟩, ⟨areaIndex (2,5,9),true,(306069/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(90109/200000)⟩, ⟨areaIndex (1,5,7),true,(340877/1000000)⟩, ⟨areaIndex (1,2,5),true,(90051/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,4,8, false⟩,[74, 112, 123, 128, 118, 17, 92],⟨areaIndex (4,6,8),true,(166523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[75, 113, 124, 129, 25, 11, 19],⟨areaIndex (5,6,7),true,(2889/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,8, true⟩,[76, 114, 125, 130, 117, 34, 32],⟨areaIndex (5,6,8),true,(22693/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,9, true⟩,[77, 115, 126, 131, 15, 105, 11],⟨areaIndex (5,6,9),true,(406671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[78, 116, 127, 132, 118, 32, 91],⟨areaIndex (6,7,9),true,(52291/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[75, 106, 7, 133, 40, 116, 92],⟨areaIndex (2,6,9),true,(102733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[74, 103, 22, 12, 124, 98, 90],⟨areaIndex (4,7,8),true,(38933/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[74, 100, 12, 13, 20, 102, 90],⟨areaIndex (3,7,9),true,(3967/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,2,6, true⟩,[73, 0, 122, 24, 131, 106, 2],⟨areaIndex (2,6,7),true,(23587/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[73, 90, 124, 127, 136, 29, 19],⟨areaIndex (1,7,8),true,(5989/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,0,1, true⟩,[73, 88, 124, 34, 81, 79],⟨areaIndex (0,1,7),false,(437029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[74, 89, 125, 35, 143, 22, 122],⟨areaIndex (1,2,7),true,(2019/12500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(2019/12500)⟩, ⟨areaIndex (0,1,7),false,(437029/1000000)⟩, ⟨areaIndex (1,7,8),true,(5989/31250)⟩,
   ⟨areaIndex (2,6,7),true,(23587/200000)⟩, ⟨areaIndex (3,7,9),true,(3967/31250)⟩, ⟨areaIndex (4,7,8),true,(38933/250000)⟩,
   ⟨areaIndex (2,6,9),true,(102733/1000000)⟩, ⟨areaIndex (6,7,9),true,(52291/500000)⟩, ⟨areaIndex (5,6,9),true,(406671/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(22693/200000)⟩, ⟨areaIndex (5,6,7),true,(2889/15625)⟩, ⟨areaIndex (4,6,8),true,(166523/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[75, 90, 126, 36, 141, 66],⟨areaIndex (1,5,7),false,(625049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[76, 91, 127, 37, 27, 115],⟨areaIndex (1,7,9),true,(15559/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,5, true⟩,[77, 92, 128, 38, 80, 64],⟨areaIndex (3,5,7),false,(323609/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,5, true⟩,[78, 93, 129, 39, 79, 63],⟨areaIndex (4,5,7),false,(635507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[78, 91, 130, 39, 138, 100, 99],⟨areaIndex (3,4,7),true,(98777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[73, 17, 120, 121, 125, 0, 24],⟨areaIndex (3,6,7),true,(23747/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[5, 16, 119, 121, 120, 4],⟨areaIndex (1,6,9),true,(126409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[6, 17, 120, 122, 130, 27, 106],⟨areaIndex (2,6,9),true,(62351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[73, 95, 6, 10, 130, 104, 103],⟨areaIndex (3,4,7),true,(101703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[25, 103, 51, 117, 121, 72],⟨areaIndex (2,4,8),false,(33177/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,4, true⟩,[23, 4, 13, 119, 146, 144, 25],⟨areaIndex (0,4,7),true,(15651/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,6, false⟩,[74, 104, 53, 115, 146, 26, 140],⟨areaIndex (0,6,8),true,(111771/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(111771/1000000)⟩, ⟨areaIndex (0,4,7),true,(15651/62500)⟩, ⟨areaIndex (2,4,8),false,(33177/50000)⟩,
   ⟨areaIndex (3,4,7),true,(101703/1000000)⟩, ⟨areaIndex (2,6,9),true,(62351/500000)⟩, ⟨areaIndex (1,6,9),true,(126409/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(23747/200000)⟩, ⟨areaIndex (3,4,7),true,(98777/1000000)⟩, ⟨areaIndex (4,5,7),false,(635507/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(323609/500000)⟩, ⟨areaIndex (1,7,9),true,(15559/100000)⟩, ⟨areaIndex (1,5,7),false,(625049/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[75, 105, 54, 116, 119, 107, 55],⟨areaIndex (3,8,9),true,(104667/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,6, false⟩,[3, 18, 113, 118, 148, 28, 1],⟨areaIndex (0,6,7),true,(14471/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[76, 103, 1, 108, 126, 77, 60],⟨areaIndex (2,4,8),false,(6483/10000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[73, 24, 26, 108, 6, 34, 9],⟨areaIndex (3,7,8),true,(158931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,6, false⟩,[12, 107, 21, 109, 31, 145, 2],⟨areaIndex (0,6,8),true,(58679/500000)⟩⟩, .regular ⟨.polynomial 43,[130, 24],⟨areaIndex (1,5,9),true,(44027/62500)⟩⟩,
   .regular ⟨.polynomial 44,[158, 33, 134],⟨areaIndex (0,1,4),true,(422681/1000000)⟩⟩, .regular ⟨.polynomial 45,[159, 5, 132],⟨areaIndex (0,1,7),true,(37721/125000)⟩⟩,
   .regular ⟨.polynomial 46,[160, 58, 13],⟨areaIndex (0,1,9),true,(71061/200000)⟩⟩, .regular ⟨.polynomial 47,[126, 121, 26],⟨areaIndex (2,4,8),true,(85433/250000)⟩⟩,
   .regular ⟨.polynomial 48,[116, 6, 113],⟨areaIndex (3,5,7),true,(344931/1000000)⟩⟩, .regular ⟨.polynomial 4,[4, 158, 163, 159, 109],⟨areaIndex (0,4,6),true,(239043/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(239043/1000000)⟩, ⟨areaIndex (3,5,7),true,(344931/1000000)⟩, ⟨areaIndex (2,4,8),true,(85433/250000)⟩,
   ⟨areaIndex (0,1,9),true,(71061/200000)⟩, ⟨areaIndex (0,1,7),true,(37721/125000)⟩, ⟨areaIndex (0,1,4),true,(422681/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(44027/62500)⟩, ⟨areaIndex (0,6,8),true,(58679/500000)⟩, ⟨areaIndex (3,7,8),true,(158931/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(6483/10000)⟩, ⟨areaIndex (0,6,7),true,(14471/125000)⟩, ⟨areaIndex (3,8,9),true,(104667/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 49,[168, 137, 164, 24, 25],⟨areaIndex (1,2,6),true,(46871/500000)⟩⟩, .regular ⟨.polynomial 50,[140, 23, 7, 138, 24],⟨areaIndex (1,6,9),true,(127961/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[138, 46, 133, 132, 42],⟨areaIndex (2,4,9),true,(111417/1000000)⟩⟩, .regular ⟨.polynomial 15,[148, 116, 9, 121, 89],⟨areaIndex (1,5,8),true,(83881/500000)⟩⟩,
   .regular ⟨.polynomial 51,[147, 117, 49, 122, 95],⟨areaIndex (3,8,9),true,(9057/40000)⟩⟩, .regular ⟨.polynomial 18,[8, 119, 155, 11, 104],⟨areaIndex (1,7,9),true,(160223/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[50, 170, 12, 165, 153, 159, 102],⟨areaIndex (0,6,9),true,(35169/250000)⟩⟩, .regular ⟨.polynomial 22,[121, 174, 157, 152, 55, 151, 100],⟨areaIndex (0,5,7),true,(108227/500000)⟩⟩,
   .regular ⟨.polynomial 24,[39, 153, 122, 65, 40, 152, 101],⟨areaIndex (5,6,7),true,(92891/500000)⟩⟩, .regular ⟨.polynomial 26,[145, 13, 167, 33, 169, 153, 113],⟨areaIndex (1,4,7),true,(27951/200000)⟩⟩,
   .regular ⟨.polynomial 27,[175, 26, 16, 169, 58, 9, 115],⟨areaIndex (2,5,6),true,(12383/62500)⟩⟩, .regular ⟨.polynomial 28,[7, 134, 124, 35, 17, 135, 100],⟨areaIndex (2,5,7),true,(1589/12500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(1589/12500)⟩, ⟨areaIndex (2,5,6),true,(12383/62500)⟩, ⟨areaIndex (1,4,7),true,(27951/200000)⟩,
   ⟨areaIndex (5,6,7),true,(92891/500000)⟩, ⟨areaIndex (0,5,7),true,(108227/500000)⟩, ⟨areaIndex (0,6,9),true,(35169/250000)⟩,
   ⟨areaIndex (1,7,9),true,(160223/1000000)⟩, ⟨areaIndex (3,8,9),true,(9057/40000)⟩, ⟨areaIndex (1,5,8),true,(83881/500000)⟩,
   ⟨areaIndex (2,4,9),true,(111417/1000000)⟩, ⟨areaIndex (1,6,9),true,(127961/1000000)⟩, ⟨areaIndex (1,2,6),true,(46871/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 30,[179, 127, 156, 163, 16, 130, 103],⟨areaIndex (0,3,7),true,(113053/500000)⟩⟩, .regular ⟨.polynomial 52,[177, 172, 12],⟨areaIndex (0,1,2),true,(139871/500000)⟩⟩,
   .regular ⟨.polynomial 31,[178, 14, 154],⟨areaIndex (0,1,4),true,(425043/1000000)⟩⟩, .regular ⟨.polynomial 32,[179, 8, 13],⟨areaIndex (0,1,9),true,(361637/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 166, 44],⟨areaIndex (0,3,9),true,(8921/20000)⟩⟩, .regular ⟨.polynomial 34,[9, 167, 131],⟨areaIndex (0,5,9),true,(201227/500000)⟩⟩,
   .regular ⟨.polynomial 35,[17, 157, 7],⟨areaIndex (1,2,5),true,(38487/100000)⟩⟩, .regular ⟨.polynomial 36,[158, 156, 10],⟨areaIndex (1,5,7),true,(185891/500000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 143, 134],⟨areaIndex (2,5,9),true,(1957/6250)⟩⟩, .regular ⟨.polynomial 53,[139, 16, 134],⟨areaIndex (3,5,9),true,(16497/40000)⟩⟩,
   .support 40 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [26, 132] ⟨areaIndex (0,2,7),true,(173613/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,4, true⟩,[133, 22, 182, 187, 8, 183],⟨areaIndex (0,4,6),true,(239549/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(239549/1000000)⟩, ⟨areaIndex (0,2,7),true,(173613/1000000)⟩, ⟨areaIndex (3,5,9),true,(16497/40000)⟩,
   ⟨areaIndex (2,5,9),true,(1957/6250)⟩, ⟨areaIndex (1,5,7),true,(185891/500000)⟩, ⟨areaIndex (1,2,5),true,(38487/100000)⟩,
   ⟨areaIndex (0,5,9),true,(201227/500000)⟩, ⟨areaIndex (0,3,9),true,(8921/20000)⟩, ⟨areaIndex (0,1,9),true,(361637/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(425043/1000000)⟩, ⟨areaIndex (0,1,2),true,(139871/500000)⟩, ⟨areaIndex (0,3,7),true,(113053/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[134, 23, 183, 188, 16, 4, 12],⟨areaIndex (5,6,7),true,(198769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[135, 24, 184, 189, 175, 19, 148],⟨areaIndex (6,7,9),true,(10739/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[51, 163, 36, 190, 12, 50],⟨areaIndex (1,2,6),true,(939/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[131, 160, 14, 4, 181, 29, 147],⟨areaIndex (4,7,8),true,(31531/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[131, 157, 41, 5, 11, 159, 147],⟨areaIndex (3,7,9),true,(130281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[129, 146, 180, 183, 33, 19, 9],⟨areaIndex (1,7,8),true,(1037/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[130, 147, 181, 184, 17, 45, 31],⟨areaIndex (3,7,8),true,(82407/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[130, 145, 181, 23, 17, 12, 178],⟨areaIndex (1,2,7),true,(82681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[131, 146, 182, 24, 16, 38],⟨areaIndex (1,7,9),true,(161181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[56, 8, 170, 172, 39, 0],⟨areaIndex (1,6,9),true,(128793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[57, 9, 171, 173, 181, 13, 157],⟨areaIndex (2,6,9),true,(125751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,6, false⟩,[44, 7, 159, 164, 194, 11, 42],⟨areaIndex (0,6,7),true,(29379/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(29379/250000)⟩, ⟨areaIndex (2,6,9),true,(125751/1000000)⟩, ⟨areaIndex (1,6,9),true,(128793/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(161181/1000000)⟩, ⟨areaIndex (1,2,7),true,(82681/500000)⟩, ⟨areaIndex (3,7,8),true,(82407/500000)⟩,
   ⟨areaIndex (1,7,8),true,(1037/5000)⟩, ⟨areaIndex (3,7,9),true,(130281/1000000)⟩, ⟨areaIndex (4,7,8),true,(31531/200000)⟩,
   ⟨areaIndex (1,2,6),true,(939/10000)⟩, ⟨areaIndex (6,7,9),true,(10739/100000)⟩, ⟨areaIndex (5,6,7),true,(198769/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[122, 149, 31, 154, 172, 123, 33],⟨areaIndex (2,4,8),false,(647499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,6, false⟩,[57, 152, 9, 154, 13, 190, 1],⟨areaIndex (0,6,8),true,(118033/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[175, 12],⟨areaIndex (1,5,9),true,(17681/25000)⟩⟩, .regular ⟨.polynomial 54,[203, 198, 12],⟨areaIndex (0,1,2),true,(2799/10000)⟩⟩,
   .regular ⟨.polynomial 44,[204, 16, 180],⟨areaIndex (0,1,4),true,(425549/1000000)⟩⟩, .regular ⟨.polynomial 45,[205, 5, 178],⟨areaIndex (0,1,7),true,(75879/250000)⟩⟩,
   .regular ⟨.polynomial 46,[206, 35, 8],⟨areaIndex (0,1,9),true,(362469/1000000)⟩⟩, .regular ⟨.polynomial 55,[30, 193, 14],⟨areaIndex (0,3,9),true,(449387/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[183, 181, 19],⟨areaIndex (1,5,7),true,(384769/1000000)⟩⟩, .regular ⟨.polynomial 57,[15, 12, 156],⟨areaIndex (1,8,9),true,(461581/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[175, 170, 18],⟨areaIndex (2,4,8),true,(68731/200000)⟩⟩, .regular ⟨.polynomial 48,[165, 16, 162],⟨areaIndex (3,5,7),true,(175407/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(175407/500000)⟩, ⟨areaIndex (2,4,8),true,(68731/200000)⟩, ⟨areaIndex (1,8,9),true,(461581/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(384769/1000000)⟩, ⟨areaIndex (0,3,9),true,(449387/1000000)⟩, ⟨areaIndex (0,1,9),true,(362469/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(75879/250000)⟩, ⟨areaIndex (0,1,4),true,(425549/1000000)⟩, ⟨areaIndex (0,1,2),true,(2799/10000)⟩,
   ⟨areaIndex (1,5,9),true,(17681/25000)⟩, ⟨areaIndex (0,6,8),true,(118033/1000000)⟩, ⟨areaIndex (2,4,8),false,(647499/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 4,[7, 207, 212, 208, 158],⟨areaIndex (0,4,6),true,(239657/1000000)⟩⟩, .regular ⟨.polynomial 49,[9, 186, 213, 17, 74],⟨areaIndex (1,2,6),true,(94751/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[189, 17, 11, 187, 73],⟨areaIndex (1,6,9),true,(12921/100000)⟩⟩, .regular ⟨.polynomial 13,[187, 30, 182, 181, 91],⟨areaIndex (2,4,9),true,(14043/125000)⟩⟩,
   .regular ⟨.polynomial 15,[197, 165, 13, 170, 138],⟨areaIndex (1,5,8),true,(168091/1000000)⟩⟩, .regular ⟨.polynomial 51,[196, 166, 7, 171, 144],⟨areaIndex (3,8,9),true,(57369/250000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 168, 204, 15, 153],⟨areaIndex (1,7,9),true,(161731/1000000)⟩⟩, .regular ⟨.polynomial 19,[11, 169, 205, 33, 154],⟨areaIndex (3,7,9),true,(130299/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[35, 220, 17, 215, 203, 209, 152],⟨areaIndex (0,6,9),true,(141933/1000000)⟩⟩, .regular ⟨.polynomial 22,[171, 224, 207, 202, 39, 201, 150],⟨areaIndex (0,5,7),true,(218471/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[194, 16, 216, 26, 218, 202, 162],⟨areaIndex (1,4,7),true,(14057/100000)⟩⟩, .regular ⟨.polynomial 27,[224, 24, 20, 218, 41, 9, 164],⟨areaIndex (2,5,6),true,(50453/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,6),true,(50453/250000)⟩, ⟨areaIndex (1,4,7),true,(14057/100000)⟩, ⟨areaIndex (0,5,7),true,(218471/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(141933/1000000)⟩, ⟨areaIndex (3,7,9),true,(130299/1000000)⟩, ⟨areaIndex (1,7,9),true,(161731/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(57369/250000)⟩, ⟨areaIndex (1,5,8),true,(168091/1000000)⟩, ⟨areaIndex (2,4,9),true,(14043/125000)⟩,
   ⟨areaIndex (1,6,9),true,(12921/100000)⟩, ⟨areaIndex (1,2,6),true,(94751/1000000)⟩, ⟨areaIndex (0,4,6),true,(239657/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 28,[7, 183, 173, 28, 21, 184, 149],⟨areaIndex (2,5,7),true,(63989/500000)⟩⟩, .regular ⟨.polynomial 30,[228, 176, 205, 212, 19, 179, 152],⟨areaIndex (0,3,7),true,(226589/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[226, 221, 12],⟨areaIndex (0,1,2),true,(280751/1000000)⟩⟩, .regular ⟨.polynomial 31,[227, 14, 203],⟨areaIndex (0,1,4),true,(425657/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[228, 7, 13],⟨areaIndex (0,1,9),true,(364143/1000000)⟩⟩, .regular ⟨.polynomial 33,[3, 215, 9],⟨areaIndex (0,3,9),true,(14059/31250)⟩⟩,
   .regular ⟨.polynomial 34,[8, 216, 180],⟨areaIndex (0,5,9),true,(404471/1000000)⟩⟩, .regular ⟨.polynomial 35,[17, 206, 7],⟨areaIndex (1,2,5),true,(389563/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[7, 191, 182],⟨areaIndex (2,5,9),true,(156989/500000)⟩⟩, .regular ⟨.polynomial 53,[187, 15, 182],⟨areaIndex (3,5,9),true,(103869/250000)⟩⟩,
   .support 40 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [28, 180] ⟨areaIndex (0,2,7),true,(174619/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,4, true⟩,[181, 21, 230, 235, 7, 231],⟨areaIndex (0,4,6),true,(749/3125)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(749/3125)⟩, ⟨areaIndex (0,2,7),true,(174619/1000000)⟩, ⟨areaIndex (3,5,9),true,(103869/250000)⟩,
   ⟨areaIndex (2,5,9),true,(156989/500000)⟩, ⟨areaIndex (1,2,5),true,(389563/1000000)⟩, ⟨areaIndex (0,5,9),true,(404471/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(14059/31250)⟩, ⟨areaIndex (0,1,9),true,(364143/1000000)⟩, ⟨areaIndex (0,1,4),true,(425657/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(280751/1000000)⟩, ⟨areaIndex (0,3,7),true,(226589/1000000)⟩, ⟨areaIndex (2,5,7),true,(63989/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[182, 22, 231, 236, 14, 27, 11],⟨areaIndex (5,6,7),true,(50671/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[183, 23, 232, 237, 223, 18, 196],⟨areaIndex (6,7,9),true,(1683/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[99, 211, 38, 238, 11, 42],⟨areaIndex (1,2,6),true,(94933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[179, 208, 13, 4, 229, 28, 195],⟨areaIndex (4,7,8),true,(79147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[176, 193, 227, 230, 34, 17, 31],⟨areaIndex (1,7,8),true,(42093/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[177, 194, 228, 231, 15, 92, 29],⟨areaIndex (3,7,8),true,(165907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[177, 192, 228, 20, 15, 10, 225],⟨areaIndex (1,2,7),true,(10389/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[178, 193, 229, 21, 14, 40],⟨areaIndex (1,7,9),true,(2531/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,9, true⟩,[179, 194, 230, 22, 14, 10],⟨areaIndex (3,7,9),true,(32709/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[104, 8, 218, 220, 42, 1],⟨areaIndex (1,6,9),true,(12933/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[105, 9, 219, 221, 229, 13, 205],⟨areaIndex (2,6,9),true,(62939/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,6, false⟩,[46, 7, 207, 212, 242, 11, 45],⟨areaIndex (0,6,7),true,(117663/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(117663/1000000)⟩, ⟨areaIndex (2,6,9),true,(62939/500000)⟩, ⟨areaIndex (1,6,9),true,(12933/100000)⟩,
   ⟨areaIndex (3,7,9),true,(32709/250000)⟩, ⟨areaIndex (1,7,9),true,(2531/15625)⟩, ⟨areaIndex (1,2,7),true,(10389/62500)⟩,
   ⟨areaIndex (3,7,8),true,(165907/1000000)⟩, ⟨areaIndex (1,7,8),true,(42093/200000)⟩, ⟨areaIndex (4,7,8),true,(79147/500000)⟩,
   ⟨areaIndex (1,2,6),true,(94933/1000000)⟩, ⟨areaIndex (6,7,9),true,(1683/15625)⟩, ⟨areaIndex (5,6,7),true,(50671/250000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[170, 197, 30, 202, 220, 171, 32],⟨areaIndex (2,4,8),false,(647391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,6, false⟩,[105, 200, 9, 202, 13, 238, 1],⟨areaIndex (0,6,8),true,(59037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[106, 201, 10, 203, 216, 25],⟨areaIndex (2,5,8),true,(3759/31250)⟩⟩, .regular ⟨.polynomial 43,[224, 13],⟨areaIndex (1,5,9),true,(353781/500000)⟩⟩,
   .regular ⟨.polynomial 54,[252, 247, 13],⟨areaIndex (0,1,2),true,(280933/1000000)⟩⟩, .regular ⟨.polynomial 44,[253, 17, 229],⟨areaIndex (0,1,4),true,(5321/12500)⟩⟩,
   .regular ⟨.polynomial 45,[254, 6, 227],⟨areaIndex (0,1,7),true,(303663/1000000)⟩⟩, .regular ⟨.polynomial 46,[255, 34, 9],⟨areaIndex (0,1,9),true,(364263/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[30, 242, 11],⟨areaIndex (0,3,9),true,(18017/40000)⟩⟩, .regular ⟨.polynomial 58,[14, 34, 222],⟨areaIndex (1,2,4),true,(199897/500000)⟩⟩,
   .regular ⟨.polynomial 56,[233, 231, 21],⟨areaIndex (1,5,7),true,(97171/250000)⟩⟩, .regular ⟨.polynomial 57,[18, 15, 206],⟨areaIndex (1,8,9),true,(465449/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(465449/1000000)⟩, ⟨areaIndex (1,5,7),true,(97171/250000)⟩, ⟨areaIndex (1,2,4),true,(199897/500000)⟩,
   ⟨areaIndex (0,3,9),true,(18017/40000)⟩, ⟨areaIndex (0,1,9),true,(364263/1000000)⟩, ⟨areaIndex (0,1,7),true,(303663/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(5321/12500)⟩, ⟨areaIndex (0,1,2),true,(280933/1000000)⟩, ⟨areaIndex (1,5,9),true,(353781/500000)⟩,
   ⟨areaIndex (2,5,8),true,(3759/31250)⟩, ⟨areaIndex (0,6,8),true,(59037/500000)⟩, ⟨areaIndex (2,4,8),false,(647391/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 47,[225, 220, 20],⟨areaIndex (2,4,8),true,(172147/500000)⟩⟩, .regular ⟨.polynomial 48,[215, 19, 212],⟨areaIndex (3,5,7),true,(351907/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[8, 257, 262, 258, 208],⟨areaIndex (0,4,6),true,(47937/200000)⟩⟩, .regular ⟨.polynomial 49,[10, 236, 263, 20, 124],⟨areaIndex (1,2,6),true,(19031/200000)⟩⟩,
   .regular ⟨.polynomial 50,[239, 20, 12, 237, 123],⟨areaIndex (1,6,9),true,(64689/500000)⟩⟩, .regular ⟨.polynomial 13,[237, 32, 232, 231, 141],⟨areaIndex (2,4,9),true,(112457/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[12, 5, 256, 8, 205],⟨areaIndex (1,4,8),true,(52157/250000)⟩⟩, .regular ⟨.polynomial 15,[248, 216, 15, 221, 189],⟨areaIndex (1,5,8),true,(168129/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[247, 217, 8, 222, 195],⟨areaIndex (3,8,9),true,(46109/200000)⟩⟩, .regular ⟨.polynomial 18,[13, 219, 255, 17, 204],⟨areaIndex (1,7,9),true,(162051/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[13, 220, 256, 36, 205],⟨areaIndex (3,7,9),true,(130917/1000000)⟩⟩, .regular ⟨.polynomial 20,[38, 271, 19, 266, 254, 260, 203],⟨areaIndex (0,6,9),true,(35521/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(35521/250000)⟩, ⟨areaIndex (3,7,9),true,(130917/1000000)⟩, ⟨areaIndex (1,7,9),true,(162051/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(46109/200000)⟩, ⟨areaIndex (1,5,8),true,(168129/1000000)⟩, ⟨areaIndex (1,4,8),true,(52157/250000)⟩,
   ⟨areaIndex (2,4,9),true,(112457/1000000)⟩, ⟨areaIndex (1,6,9),true,(64689/500000)⟩, ⟨areaIndex (1,2,6),true,(19031/200000)⟩,
   ⟨areaIndex (0,4,6),true,(47937/200000)⟩, ⟨areaIndex (3,5,7),true,(351907/1000000)⟩, ⟨areaIndex (2,4,8),true,(172147/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 22,[222, 275, 258, 253, 41, 252, 201],⟨areaIndex (0,5,7),true,(43751/200000)⟩⟩, .regular ⟨.polynomial 26,[245, 18, 267, 30, 269, 253, 213],⟨areaIndex (1,4,7),true,(140719/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[275, 27, 22, 269, 43, 10, 215],⟨areaIndex (2,5,6),true,(25313/125000)⟩⟩, .regular ⟨.polynomial 28,[7, 234, 224, 32, 23, 235, 200],⟨areaIndex (2,5,7),true,(2002/15625)⟩⟩,
   .regular ⟨.polynomial 30,[279, 227, 256, 263, 21, 230, 203],⟨areaIndex (0,3,7),true,(22663/100000)⟩⟩, .regular ⟨.polynomial 52,[277, 272, 13],⟨areaIndex (0,1,2),true,(56231/200000)⟩⟩,
   .regular ⟨.polynomial 31,[278, 15, 254],⟨areaIndex (0,1,4),true,(85137/200000)⟩⟩, .regular ⟨.polynomial 32,[279, 7, 14],⟨areaIndex (0,1,9),true,(182231/500000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 266, 9],⟨areaIndex (0,3,9),true,(450547/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 267, 231],⟨areaIndex (0,5,9),true,(80951/200000)⟩⟩,
   .regular ⟨.polynomial 35,[18, 257, 7],⟨areaIndex (1,2,5),true,(390659/1000000)⟩⟩, .regular ⟨.polynomial 38,[7, 242, 233],⟨areaIndex (2,5,9),true,(19633/62500)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(19633/62500)⟩, ⟨areaIndex (1,2,5),true,(390659/1000000)⟩, ⟨areaIndex (0,5,9),true,(80951/200000)⟩,
   ⟨areaIndex (0,3,9),true,(450547/1000000)⟩, ⟨areaIndex (0,1,9),true,(182231/500000)⟩, ⟨areaIndex (0,1,4),true,(85137/200000)⟩,
   ⟨areaIndex (0,1,2),true,(56231/200000)⟩, ⟨areaIndex (0,3,7),true,(22663/100000)⟩, ⟨areaIndex (2,5,7),true,(2002/15625)⟩,
   ⟨areaIndex (2,5,6),true,(25313/125000)⟩, ⟨areaIndex (1,4,7),true,(140719/1000000)⟩, ⟨areaIndex (0,5,7),true,(43751/200000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 53,[238, 15, 233],⟨areaIndex (3,5,9),true,(83309/200000)⟩⟩, .support 40 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [30, 231] ⟨areaIndex (0,2,7),true,(10919/62500)⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,0,4, true⟩,[232, 22, 281, 286, 7, 282],⟨areaIndex (0,4,6),true,(119843/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,4,8, false⟩,[233, 23, 282, 287, 277, 20, 26],⟨areaIndex (4,6,8),true,(34309/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[234, 24, 283, 288, 15, 29, 12],⟨areaIndex (5,6,7),true,(203753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,8, true⟩,[235, 25, 284, 289, 276, 21, 38],⟨areaIndex (5,6,8),true,(114923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[236, 26, 285, 290, 276, 20, 249],⟨areaIndex (6,7,9),true,(107781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[152, 264, 43, 291, 13, 48],⟨areaIndex (1,2,6),true,(47601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[232, 261, 15, 6, 282, 31, 248],⟨areaIndex (4,7,8),true,(19809/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[229, 246, 280, 283, 38, 19, 34],⟨areaIndex (1,7,8),true,(10563/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[229, 244, 280, 21, 16, 11, 277],⟨areaIndex (1,2,7),true,(166451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[230, 245, 281, 22, 15, 43],⟨areaIndex (1,7,9),true,(162081/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(162081/1000000)⟩, ⟨areaIndex (1,2,7),true,(166451/1000000)⟩, ⟨areaIndex (1,7,8),true,(10563/50000)⟩,
   ⟨areaIndex (4,7,8),true,(19809/125000)⟩, ⟨areaIndex (1,2,6),true,(47601/500000)⟩, ⟨areaIndex (6,7,9),true,(107781/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(114923/1000000)⟩, ⟨areaIndex (5,6,7),true,(203753/1000000)⟩, ⟨areaIndex (4,6,8),true,(34309/200000)⟩,
   ⟨areaIndex (0,4,6),true,(119843/500000)⟩, ⟨areaIndex (0,2,7),true,(10919/62500)⟩, ⟨areaIndex (3,5,9),true,(83309/200000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,9, true⟩,[231, 246, 282, 23, 15, 11],⟨areaIndex (3,7,9),true,(131097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[225, 169, 272, 273, 277, 148, 35],⟨areaIndex (3,6,7),true,(60629/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[157, 9, 271, 273, 46, 2],⟨areaIndex (1,6,9),true,(8087/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[158, 10, 272, 274, 282, 15, 258],⟨areaIndex (2,6,9),true,(125901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,6, false⟩,[51, 7, 260, 265, 295, 13, 50],⟨areaIndex (0,6,7),true,(117673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[223, 250, 32, 255, 273, 224, 35],⟨areaIndex (2,4,8),false,(323689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[220, 12, 14, 255, 153, 40, 4],⟨areaIndex (3,7,8),true,(20763/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,6, false⟩,[159, 254, 10, 256, 16, 292, 2],⟨areaIndex (0,6,8),true,(29519/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[160, 255, 11, 257, 270, 28],⟨areaIndex (2,5,8),true,(12031/100000)⟩⟩, .regular ⟨.polynomial 43,[278, 14],⟨areaIndex (1,5,9),true,(707631/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[306, 301, 14],⟨areaIndex (0,1,2),true,(140601/500000)⟩⟩, .regular ⟨.polynomial 44,[307, 20, 283],⟨areaIndex (0,1,4),true,(212843/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(212843/500000)⟩, ⟨areaIndex (0,1,2),true,(140601/500000)⟩, ⟨areaIndex (1,5,9),true,(707631/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(12031/100000)⟩, ⟨areaIndex (0,6,8),true,(29519/250000)⟩, ⟨areaIndex (3,7,8),true,(20763/125000)⟩,
   ⟨areaIndex (2,4,8),false,(323689/500000)⟩, ⟨areaIndex (0,6,7),true,(117673/1000000)⟩, ⟨areaIndex (2,6,9),true,(125901/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(8087/62500)⟩, ⟨areaIndex (3,6,7),true,(60629/500000)⟩, ⟨areaIndex (3,7,9),true,(131097/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 45,[308, 7, 281],⟨areaIndex (0,1,7),true,(303673/1000000)⟩⟩, .regular ⟨.polynomial 46,[309, 37, 10],⟨areaIndex (0,1,9),true,(91119/250000)⟩⟩,
   .regular ⟨.polynomial 55,[33, 296, 13],⟨areaIndex (0,3,9),true,(450727/1000000)⟩⟩, .regular ⟨.polynomial 58,[16, 37, 276],⟨areaIndex (1,2,4),true,(40017/100000)⟩⟩,
   .regular ⟨.polynomial 56,[287, 285, 23],⟨areaIndex (1,5,7),true,(389753/1000000)⟩⟩, .regular ⟨.polynomial 57,[19, 17, 260],⟨areaIndex (1,8,9),true,(466341/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[279, 274, 21],⟨areaIndex (2,4,8),true,(43059/125000)⟩⟩, .regular ⟨.polynomial 48,[269, 12, 266],⟨areaIndex (3,5,7),true,(44013/125000)⟩⟩,
   .regular ⟨.polynomial 49,[9, 289, 316, 21, 177],⟨areaIndex (1,2,6),true,(4763/50000)⟩⟩, .regular ⟨.polynomial 50,[292, 21, 11, 290, 176],⟨areaIndex (1,6,9),true,(129403/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[10, 3, 308, 6, 257],⟨areaIndex (1,4,8),true,(208757/1000000)⟩⟩, .regular ⟨.polynomial 15,[300, 268, 13, 273, 241],⟨areaIndex (1,5,8),true,(168137/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(168137/1000000)⟩, ⟨areaIndex (1,4,8),true,(208757/1000000)⟩, ⟨areaIndex (1,6,9),true,(129403/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(4763/50000)⟩, ⟨areaIndex (3,5,7),true,(44013/125000)⟩, ⟨areaIndex (2,4,8),true,(43059/125000)⟩,
   ⟨areaIndex (1,8,9),true,(466341/1000000)⟩, ⟨areaIndex (1,5,7),true,(389753/1000000)⟩, ⟨areaIndex (1,2,4),true,(40017/100000)⟩,
   ⟨areaIndex (0,3,9),true,(450727/1000000)⟩, ⟨areaIndex (0,1,9),true,(91119/250000)⟩, ⟨areaIndex (0,1,7),true,(303673/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 51,[299, 269, 6, 274, 247],⟨areaIndex (3,8,9),true,(230791/1000000)⟩⟩, .regular ⟨.polynomial 18,[11, 271, 307, 15, 256],⟨areaIndex (1,7,9),true,(162093/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[11, 272, 308, 37, 257],⟨areaIndex (3,7,9),true,(32781/250000)⟩⟩, .regular ⟨.polynomial 20,[39, 323, 17, 318, 306, 312, 255],⟨areaIndex (0,6,9),true,(4441/31250)⟩⟩,
   .regular ⟨.polynomial 22,[274, 327, 310, 305, 42, 304, 253],⟨areaIndex (0,5,7),true,(43759/200000)⟩⟩, .regular ⟨.polynomial 26,[297, 16, 319, 30, 321, 305, 265],⟨areaIndex (1,4,7),true,(70377/500000)⟩⟩,
   .regular ⟨.polynomial 27,[327, 26, 20, 321, 44, 9, 267],⟨areaIndex (2,5,6),true,(202641/1000000)⟩⟩, .regular ⟨.polynomial 28,[7, 286, 276, 32, 21, 287, 252],⟨areaIndex (2,5,7),true,(64083/500000)⟩⟩,
   .regular ⟨.polynomial 30,[331, 279, 308, 315, 19, 282, 255],⟨areaIndex (0,3,7),true,(28329/125000)⟩⟩, .regular ⟨.polynomial 52,[329, 324, 12],⟨areaIndex (0,1,2),true,(14063/50000)⟩⟩,
   .regular ⟨.polynomial 32,[330, 6, 12],⟨areaIndex (0,1,9),true,(72903/200000)⟩⟩, .regular ⟨.polynomial 33,[2, 317, 8],⟨areaIndex (0,3,9),true,(112689/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(112689/250000)⟩, ⟨areaIndex (0,1,9),true,(72903/200000)⟩, ⟨areaIndex (0,1,2),true,(14063/50000)⟩,
   ⟨areaIndex (0,3,7),true,(28329/125000)⟩, ⟨areaIndex (2,5,7),true,(64083/500000)⟩, ⟨areaIndex (2,5,6),true,(202641/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(70377/500000)⟩, ⟨areaIndex (0,5,7),true,(43759/200000)⟩, ⟨areaIndex (0,6,9),true,(4441/31250)⟩,
   ⟨areaIndex (3,7,9),true,(32781/250000)⟩, ⟨areaIndex (1,7,9),true,(162093/1000000)⟩, ⟨areaIndex (3,8,9),true,(230791/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 34,[7, 318, 282],⟨areaIndex (0,5,9),true,(80959/200000)⟩⟩, .regular ⟨.polynomial 35,[16, 308, 6],⟨areaIndex (1,2,5),true,(390901/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 293, 284],⟨areaIndex (2,5,9),true,(157083/500000)⟩⟩, .regular ⟨.polynomial 53,[289, 14, 284],⟨areaIndex (3,5,9),true,(416791/1000000)⟩⟩,
   .support 40 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [27, 282] ⟨areaIndex (0,2,7),true,(174709/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,4,8, false⟩,[283, 20, 332, 337, 327, 18, 22],⟨areaIndex (4,6,8),true,(171611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[284, 21, 333, 338, 13, 25, 10],⟨areaIndex (5,6,7),true,(102017/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,8, true⟩,[285, 22, 334, 339, 326, 19, 34],⟨areaIndex (5,6,8),true,(11493/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[286, 23, 335, 340, 326, 18, 299],⟨areaIndex (6,7,9),true,(10779/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[202, 314, 40, 341, 11, 46],⟨areaIndex (1,2,6),true,(95273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[282, 311, 13, 5, 332, 27, 298],⟨areaIndex (4,7,8),true,(158519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[279, 296, 330, 333, 34, 17, 30],⟨areaIndex (1,7,8),true,(52867/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(52867/250000)⟩, ⟨areaIndex (4,7,8),true,(158519/1000000)⟩, ⟨areaIndex (1,2,6),true,(95273/1000000)⟩,
   ⟨areaIndex (6,7,9),true,(10779/100000)⟩, ⟨areaIndex (5,6,8),true,(11493/100000)⟩, ⟨areaIndex (5,6,7),true,(102017/500000)⟩,
   ⟨areaIndex (4,6,8),true,(171611/1000000)⟩, ⟨areaIndex (0,2,7),true,(174709/1000000)⟩, ⟨areaIndex (3,5,9),true,(416791/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(157083/500000)⟩, ⟨areaIndex (1,2,5),true,(390901/1000000)⟩, ⟨areaIndex (0,5,9),true,(80959/200000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[279, 294, 330, 19, 14, 10, 327],⟨areaIndex (1,2,7),true,(166503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[280, 295, 331, 20, 14, 39],⟨areaIndex (1,7,9),true,(162099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,9, true⟩,[281, 296, 332, 21, 14, 10],⟨areaIndex (3,7,9),true,(65583/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[275, 219, 322, 323, 327, 198, 31],⟨areaIndex (3,6,7),true,(121279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[207, 9, 321, 323, 42, 2],⟨areaIndex (1,6,9),true,(25881/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[208, 10, 322, 324, 332, 14, 308],⟨areaIndex (2,6,9),true,(62953/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,6, false⟩,[48, 7, 310, 315, 345, 63, 46],⟨areaIndex (0,6,7),true,(58837/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[269, 11, 13, 304, 202, 35, 3],⟨areaIndex (3,7,8),true,(166179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[208, 303, 9, 305, 318, 24],⟨areaIndex (2,5,8),true,(24063/200000)⟩⟩, .regular ⟨.polynomial 43,[326, 12],⟨areaIndex (1,5,9),true,(17691/25000)⟩⟩,
   .regular ⟨.polynomial 54,[354, 349, 12],⟨areaIndex (0,1,2),true,(281273/1000000)⟩⟩, .regular ⟨.polynomial 45,[355, 4, 328],⟨areaIndex (0,1,7),true,(151837/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(151837/500000)⟩, ⟨areaIndex (0,1,2),true,(281273/1000000)⟩, ⟨areaIndex (1,5,9),true,(17691/25000)⟩,
   ⟨areaIndex (2,5,8),true,(24063/200000)⟩, ⟨areaIndex (3,7,8),true,(166179/1000000)⟩, ⟨areaIndex (0,6,7),true,(58837/500000)⟩,
   ⟨areaIndex (2,6,9),true,(62953/500000)⟩, ⟨areaIndex (1,6,9),true,(25881/200000)⟩, ⟨areaIndex (3,6,7),true,(121279/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(65583/500000)⟩, ⟨areaIndex (1,7,9),true,(162099/1000000)⟩, ⟨areaIndex (1,2,7),true,(166503/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 46,[356, 32, 7],⟨areaIndex (0,1,9),true,(364517/1000000)⟩⟩, .regular ⟨.polynomial 55,[28, 343, 10],⟨areaIndex (0,3,9),true,(225399/500000)⟩⟩,
   .regular ⟨.polynomial 58,[13, 32, 323],⟨areaIndex (1,2,4),true,(400257/1000000)⟩⟩, .regular ⟨.polynomial 56,[334, 332, 20],⟨areaIndex (1,5,7),true,(195017/500000)⟩⟩,
   .regular ⟨.polynomial 57,[16, 14, 307],⟨areaIndex (1,8,9),true,(466567/1000000)⟩⟩, .regular ⟨.polynomial 47,[326, 321, 18],⟨areaIndex (2,4,8),true,(344519/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[316, 10, 313],⟨areaIndex (3,5,7),true,(352179/1000000)⟩⟩, .regular ⟨.polynomial 49,[8, 336, 363, 18, 224],⟨areaIndex (1,2,6),true,(47643/500000)⟩⟩,
   .regular ⟨.polynomial 50,[339, 18, 10, 337, 223],⟨areaIndex (1,6,9),true,(129407/1000000)⟩⟩, .regular ⟨.polynomial 59,[57, 3, 355, 6, 304],⟨areaIndex (1,4,8),true,(52197/250000)⟩⟩,
   .regular ⟨.polynomial 15,[347, 315, 12, 320, 288],⟨areaIndex (1,5,8),true,(84069/500000)⟩⟩, .regular ⟨.polynomial 51,[346, 316, 6, 321, 294],⟨areaIndex (3,8,9),true,(115427/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(115427/500000)⟩, ⟨areaIndex (1,5,8),true,(84069/500000)⟩, ⟨areaIndex (1,4,8),true,(52197/250000)⟩,
   ⟨areaIndex (1,6,9),true,(129407/1000000)⟩, ⟨areaIndex (1,2,6),true,(47643/500000)⟩, ⟨areaIndex (3,5,7),true,(352179/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(344519/1000000)⟩, ⟨areaIndex (1,8,9),true,(466567/1000000)⟩, ⟨areaIndex (1,5,7),true,(195017/500000)⟩,
   ⟨areaIndex (1,2,4),true,(400257/1000000)⟩, ⟨areaIndex (0,3,9),true,(225399/500000)⟩, ⟨areaIndex (0,1,9),true,(364517/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 18,[11, 318, 354, 14, 303],⟨areaIndex (1,7,9),true,(162101/1000000)⟩⟩, .regular ⟨.polynomial 19,[11, 319, 355, 33, 304],⟨areaIndex (3,7,9),true,(32793/250000)⟩⟩,
   .regular ⟨.polynomial 20,[35, 370, 16, 365, 353, 359, 302],⟨areaIndex (0,6,9),true,(71059/500000)⟩⟩, .regular ⟨.polynomial 22,[321, 374, 357, 352, 38, 351, 300],⟨areaIndex (0,5,7),true,(547/2500)⟩⟩,
   .regular ⟨.polynomial 26,[344, 16, 366, 27, 368, 352, 312],⟨areaIndex (1,4,7),true,(70381/500000)⟩⟩, .regular ⟨.polynomial 27,[374, 23, 19, 368, 40, 9, 314],⟨areaIndex (2,5,6),true,(50667/250000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 333, 323, 29, 20, 334, 299],⟨areaIndex (2,5,7),true,(128173/1000000)⟩⟩, .regular ⟨.polynomial 30,[378, 326, 355, 362, 19, 329, 302],⟨areaIndex (0,3,7),true,(226633/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[376, 371, 12],⟨areaIndex (0,1,2),true,(140643/500000)⟩⟩, .regular ⟨.polynomial 32,[377, 6, 12],⟨areaIndex (0,1,9),true,(14581/40000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 364, 8],⟨areaIndex (0,3,9),true,(90161/200000)⟩⟩, .regular ⟨.polynomial 34,[7, 365, 329],⟨areaIndex (0,5,9),true,(253/625)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(253/625)⟩, ⟨areaIndex (0,3,9),true,(90161/200000)⟩, ⟨areaIndex (0,1,9),true,(14581/40000)⟩,
   ⟨areaIndex (0,1,2),true,(140643/500000)⟩, ⟨areaIndex (0,3,7),true,(226633/1000000)⟩, ⟨areaIndex (2,5,7),true,(128173/1000000)⟩,
   ⟨areaIndex (2,5,6),true,(50667/250000)⟩, ⟨areaIndex (1,4,7),true,(70381/500000)⟩, ⟨areaIndex (0,5,7),true,(547/2500)⟩,
   ⟨areaIndex (0,6,9),true,(71059/500000)⟩, ⟨areaIndex (3,7,9),true,(32793/250000)⟩, ⟨areaIndex (1,7,9),true,(162101/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 35,[16, 355, 6],⟨areaIndex (1,2,5),true,(195477/500000)⟩⟩, .regular ⟨.polynomial 38,[6, 340, 331],⟨areaIndex (2,5,9),true,(314173/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[336, 14, 331],⟨areaIndex (3,5,9),true,(208427/500000)⟩⟩, .support 40 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [27, 329] ⟨areaIndex (0,2,7),true,(17471/100000)⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,4,8, false⟩,[330, 20, 379, 384, 374, 18, 22],⟨areaIndex (4,6,8),true,(171627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[331, 21, 380, 385, 13, 25, 10],⟨areaIndex (5,6,7),true,(40821/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,8, true⟩,[332, 22, 381, 386, 373, 19, 33],⟨areaIndex (5,6,8),true,(114931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[333, 23, 382, 387, 373, 18, 346],⟨areaIndex (6,7,9),true,(6737/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[249, 361, 37, 388, 11, 43],⟨areaIndex (1,2,6),true,(95289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[329, 358, 13, 5, 379, 27, 345],⟨areaIndex (4,7,8),true,(39633/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[326, 343, 377, 380, 34, 17, 30],⟨areaIndex (1,7,8),true,(105761/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[326, 341, 377, 19, 14, 10, 374],⟨areaIndex (1,2,7),true,(33303/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(33303/200000)⟩, ⟨areaIndex (1,7,8),true,(105761/500000)⟩, ⟨areaIndex (4,7,8),true,(39633/250000)⟩,
   ⟨areaIndex (1,2,6),true,(95289/1000000)⟩, ⟨areaIndex (6,7,9),true,(6737/62500)⟩, ⟨areaIndex (5,6,8),true,(114931/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(40821/200000)⟩, ⟨areaIndex (4,6,8),true,(171627/1000000)⟩, ⟨areaIndex (0,2,7),true,(17471/100000)⟩,
   ⟨areaIndex (3,5,9),true,(208427/500000)⟩, ⟨areaIndex (2,5,9),true,(314173/1000000)⟩, ⟨areaIndex (1,2,5),true,(195477/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[327, 342, 378, 20, 14, 38],⟨areaIndex (1,7,9),true,(81051/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,9, true⟩,[328, 343, 379, 21, 14, 10],⟨areaIndex (3,7,9),true,(131183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[322, 266, 369, 370, 374, 245, 31],⟨areaIndex (3,6,7),true,(121287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[254, 9, 368, 370, 378, 13, 354],⟨areaIndex (2,6,9),true,(125907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[314, 9, 11, 349, 247, 33, 1],⟨areaIndex (3,7,8),true,(33241/200000)⟩⟩, .regular ⟨.polynomial 43,[370, 9],⟨areaIndex (1,5,9),true,(353821/500000)⟩⟩,
   .regular ⟨.polynomial 54,[398, 393, 9],⟨areaIndex (0,1,2),true,(281289/1000000)⟩⟩, .regular ⟨.polynomial 55,[23, 385, 5],⟨areaIndex (0,3,9),true,(7044/15625)⟩⟩,
   .regular ⟨.polynomial 58,[8, 27, 365],⟨areaIndex (1,2,4),true,(400277/1000000)⟩⟩, .regular ⟨.polynomial 56,[376, 374, 15],⟨areaIndex (1,5,7),true,(78021/200000)⟩⟩,
   .regular ⟨.polynomial 57,[11, 9, 349],⟨areaIndex (1,8,9),true,(7291/15625)⟩⟩, .regular ⟨.polynomial 47,[368, 363, 13],⟨areaIndex (2,4,8),true,(86133/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(86133/250000)⟩, ⟨areaIndex (1,8,9),true,(7291/15625)⟩, ⟨areaIndex (1,5,7),true,(78021/200000)⟩,
   ⟨areaIndex (1,2,4),true,(400277/1000000)⟩, ⟨areaIndex (0,3,9),true,(7044/15625)⟩, ⟨areaIndex (0,1,2),true,(281289/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(353821/500000)⟩, ⟨areaIndex (3,7,8),true,(33241/200000)⟩, ⟨areaIndex (2,6,9),true,(125907/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(121287/1000000)⟩, ⟨areaIndex (3,7,9),true,(131183/1000000)⟩, ⟨areaIndex (1,7,9),true,(81051/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 48,[358, 7, 355],⟨areaIndex (3,5,7),true,(70441/200000)⟩⟩, .regular ⟨.polynomial 49,[6, 378, 405, 13, 266],⟨areaIndex (1,2,6),true,(23823/250000)⟩⟩,
   .regular ⟨.polynomial 59,[98, 2, 396, 5, 345],⟨areaIndex (1,4,8),true,(208797/1000000)⟩⟩, .regular ⟨.polynomial 51,[386, 356, 4, 361, 334],⟨areaIndex (3,8,9),true,(230869/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[30, 358, 394, 10, 343],⟨areaIndex (1,7,9),true,(162103/1000000)⟩⟩, .regular ⟨.polynomial 19,[9, 359, 395, 26, 344],⟨areaIndex (3,7,9),true,(8199/62500)⟩⟩,
   .regular ⟨.polynomial 22,[360, 413, 396, 391, 30, 390, 339],⟨areaIndex (0,5,7),true,(218801/1000000)⟩⟩, .regular ⟨.polynomial 26,[383, 55, 405, 19, 407, 391, 351],⟨areaIndex (1,4,7),true,(35191/250000)⟩⟩,
   .regular ⟨.polynomial 27,[413, 16, 14, 407, 32, 6, 353],⟨areaIndex (2,5,6),true,(202673/1000000)⟩⟩, .regular ⟨.polynomial 52,[413, 408, 7],⟨areaIndex (0,1,2),true,(70323/250000)⟩⟩,
   .regular ⟨.polynomial 33,[38, 400, 4],⟨areaIndex (0,3,9),true,(450817/1000000)⟩⟩, .regular ⟨.polynomial 34,[4, 401, 365],⟨areaIndex (0,5,9),true,(404801/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(404801/1000000)⟩, ⟨areaIndex (0,3,9),true,(450817/1000000)⟩, ⟨areaIndex (0,1,2),true,(70323/250000)⟩,
   ⟨areaIndex (2,5,6),true,(202673/1000000)⟩, ⟨areaIndex (1,4,7),true,(35191/250000)⟩, ⟨areaIndex (0,5,7),true,(218801/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(8199/62500)⟩, ⟨areaIndex (1,7,9),true,(162103/1000000)⟩, ⟨areaIndex (3,8,9),true,(230869/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(208797/1000000)⟩, ⟨areaIndex (1,2,6),true,(23823/250000)⟩, ⟨areaIndex (3,5,7),true,(70441/200000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 35,[10, 391, 3],⟨areaIndex (1,2,5),true,(78193/200000)⟩⟩, .regular ⟨.polynomial 53,[371, 9, 366],⟨areaIndex (3,5,9),true,(416869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,4,8, false⟩,[364, 12, 413, 418, 408, 11, 14],⟨areaIndex (4,6,8),true,(10727/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[280, 392, 68, 419, 5, 27],⟨areaIndex (1,2,6),true,(95293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[356, 373, 407, 410, 64, 8, 18],⟨areaIndex (1,7,8),true,(13221/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[356, 371, 407, 10, 7, 4, 404],⟨areaIndex (1,2,7),true,(83259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,9, true⟩,[357, 372, 408, 11, 7, 4],⟨areaIndex (3,7,9),true,(131187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[351, 295, 398, 399, 403, 274, 18],⟨areaIndex (3,6,7),true,(12129/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[342, 37, 5, 377, 275, 19, 0],⟨areaIndex (3,7,8),true,(166213/1000000)⟩⟩, .regular ⟨.polynomial 54,[425, 420, 5],⟨areaIndex (0,1,2),true,(281293/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[50, 412, 3],⟨areaIndex (0,3,9),true,(22541/50000)⟩⟩, .regular ⟨.polynomial 57,[6, 18, 374],⟨areaIndex (1,8,9),true,(466639/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(466639/1000000)⟩, ⟨areaIndex (0,3,9),true,(22541/50000)⟩, ⟨areaIndex (0,1,2),true,(281293/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(166213/1000000)⟩, ⟨areaIndex (3,6,7),true,(12129/100000)⟩, ⟨areaIndex (3,7,9),true,(131187/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(83259/500000)⟩, ⟨areaIndex (1,7,8),true,(13221/62500)⟩, ⟨areaIndex (1,2,6),true,(95293/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(10727/62500)⟩, ⟨areaIndex (3,5,9),true,(416869/1000000)⟩, ⟨areaIndex (1,2,5),true,(78193/200000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 48,[382, 3, 379],⟨areaIndex (3,5,7),true,(352213/1000000)⟩⟩, .regular ⟨.polynomial 49,[3, 402, 429, 7, 290],⟨areaIndex (1,2,6),true,(47647/500000)⟩⟩,
   .regular ⟨.polynomial 51,[409, 379, 2, 384, 357],⟨areaIndex (3,8,9),true,(115437/500000)⟩⟩, .regular ⟨.polynomial 52,[431, 426, 1],⟨areaIndex (0,1,2),true,(140647/500000)⟩⟩,
   .regular ⟨.polynomial 53,[386, 1, 381],⟨areaIndex (3,5,9),true,(208437/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,9, true⟩,[368, 383, 419, 22, 6, 0],⟨areaIndex (3,7,9),true,(32797/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[362, 306, 409, 410, 414, 285, 5],⟨areaIndex (3,6,7),true,(121291/1000000)⟩⟩, .regular ⟨.polynomial 60,[0, 1, 47],⟨areaIndex (3,6,9),true,(360271/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(360271/1000000)⟩, ⟨areaIndex (3,6,7),true,(121291/1000000)⟩, ⟨areaIndex (3,7,9),true,(32797/250000)⟩,
   ⟨areaIndex (3,5,9),true,(208437/500000)⟩, ⟨areaIndex (0,1,2),true,(140647/500000)⟩, ⟨areaIndex (3,8,9),true,(115437/500000)⟩,
   ⟨areaIndex (1,2,6),true,(47647/500000)⟩, ⟨areaIndex (3,5,7),true,(352213/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(140647/500000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(151837/500000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(404801/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(47647/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(84069/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(323609/500000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,6,9),true,(360271/1000000)⟩, ⟨areaIndex (6,7,9),true,(6737/62500)⟩]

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
  have hsub : exported.all (state29.contains) = true := by decide +kernel
  intro e he
  exact hb30 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhlmpStage1
