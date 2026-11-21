module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmHHmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhhmpStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((48113/125000),(595533/1000000)), ((18899/125000),(201211/500000)), ((347/500),(880703/1000000)), ((638547/1000000),(907/1000)), ((347/500),(880703/1000000)), ((789371/1000000),(1)), ((110443/500000),(472321/1000000)), ((25987/200000),(340573/1000000)), ((277983/500000),(787703/1000000)), ((133249/500000),(17831/31250)), ((70551/200000),(135033/250000)), ((736863/1000000),(437097/500000)), ((839543/1000000),(1)), ((63739/500000),(44543/100000))]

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
  [⟨areaIndex (4,5,8),false,(231745545311/1000000000000)⟩, ⟨areaIndex (2,8,9),false,(8390082487/20000000000)⟩, ⟨areaIndex (2,5,9),false,(30756421/50000000)⟩,
   ⟨areaIndex (2,4,8),false,(131987/250000)⟩, ⟨areaIndex (2,4,5),false,(880703/1000000)⟩, ⟨areaIndex (1,8,9),false,(358164006319/500000000000)⟩,
   ⟨areaIndex (1,5,9),false,(11451918157/12500000000)⟩, ⟨areaIndex (1,4,5),false,(880703/1000000)⟩, ⟨areaIndex (1,3,9),false,(41354031861/62500000000)⟩,
   ⟨areaIndex (1,3,5),false,(123242393/125000000)⟩, ⟨areaIndex (1,2,8),false,(318867069567/500000000000)⟩, ⟨areaIndex (1,2,5),false,(729511/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(729511/1000000)⟩, ⟨areaIndex (1,2,3),false,(661666477/1000000000)⟩, ⟨areaIndex (0,5,9),false,(76887/125000)⟩,
   ⟨areaIndex (0,4,9),false,(420905925239/500000000000)⟩, ⟨areaIndex (0,4,5),false,(67714611561/125000000000)⟩, ⟨areaIndex (0,3,5),false,(76887/125000)⟩,
   ⟨areaIndex (0,2,9),false,(245680759/500000000)⟩, ⟨areaIndex (0,2,4),false,(880703/1000000)⟩, ⟨areaIndex (0,2,3),false,(869842921301/1000000000000)⟩,
   ⟨areaIndex (0,1,9),false,(71604828403/125000000000)⟩, ⟨areaIndex (0,1,7),false,(465332251027/1000000000000)⟩, ⟨areaIndex (0,1,5),false,(15470510157/62500000000)⟩,
   ⟨areaIndex (0,1,4),false,(687254118773/1000000000000)⟩, ⟨areaIndex (0,1,2),false,(434447874363/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (4,5,9),true,(19243579/50000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,6),true,(116647188819/1000000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩,
   ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(121009454689/1000000000000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(119297/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(123431441093/500000000000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(34085828663/125000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(45542256517/62500000000)⟩, ⟨areaIndex (1,3,4),true,(163777133/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(26941834377/250000000000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(443738920581/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(22304560509/125000000000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(61632052683/200000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(2952971807/15625000000)⟩,
   ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(5626890163/15625000000)⟩, ⟨areaIndex (0,1,3),true,(52906599057/125000000000)⟩, ⟨areaIndex (0,1,2),true,(279/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,8) true false
      [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10])] (231745545311/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (8390082487/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (30756421/50000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (358164006319/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (11451918157/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (41354031861/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (123242393/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (318867069567/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (729511/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (729511/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (661666477/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (76887/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (420905925239/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (67714611561/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (76887/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (245680759/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (869842921301/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (71604828403/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (465332251027/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (15470510157/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (687254118773/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (434447874363/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (19243579/50000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 7]), ((1),[3, 4]), ((1),[7]), ((1),[6]), ((-1),[]), ((-1),[3, 6])] (116647188819/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (121009454689/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (123431441093/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (34085828663/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (45542256517/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (26941834377/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (443738920581/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (22304560509/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (61632052683/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (2952971807/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (5626890163/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (52906599057/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,4,5) 6

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,6⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,1,4,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,5,6⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,3,4,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,4,5,6,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,0,1,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨8,1,2,5,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,1,2,5,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 2 1 3 4 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 2 3 4 6 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 4 3 5 7 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 4 3 5 8 9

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

def relation25 : Relation := .six 1 5 0 3 4 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 4 0 1 3 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 2 6 0 1 5 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 3 5 0 1 4 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 5 9 2 4 7 8

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,1,4,6)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,1,6,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,3,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,5,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,7,8,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (1,2,4,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,2,5,6)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,3,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,5,6,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,4,6,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,4,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (2,5,7,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (3,5,7,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (3,5,8,9)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (4,6,7,9)

def clause44 : Clause := [(relation44.index facts false).getD []]

def terms45 : SignedPoly := [((1),[(0,1,4),(0,1,7)]), ((-1023/1000),[(0,1,4)]), ((-1023/1000),[(0,4,7)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 4) (c := 3) (d := 7) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms46 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms47 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(1,6,7)]), ((1),[(6,7,9)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation48 : Relation := .fan (0,1,4) 6

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (0,1,7) 6

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (0,1,9) 6

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,4,9) 7

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .fan (0,8,9) 7

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (1,5,7) 6

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (2,4,6) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (2,4,8) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (2,5,9) 7

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (3,5,7) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (3,5,9) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨1,0,2,6,7⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨1,5,6,7,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 0 7 1 2 8 9

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 1 7 0 2 3 4

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 5 9 0 1 3 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (0,1,2,6)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,4,7,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (0,1,2) 6

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (1,2,4) 7

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (3,6,9) 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def terms71 : SignedPoly := [((-1),[(2,4,8),(2,8,9)]), ((-1023/1000),[(2,4,8)]), ((1023/1000),[(4,8,9)])]

def clause71 : Clause := [(terms71.index facts).getD []]

theorem clause71_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause71).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms71 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms71,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation72 : Relation := .fan (4,5,9) 8

def clause72 : Clause := [(relation72.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   clause71_holds S hs,
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[73, 71, 29],⟨areaIndex (0,5,9),true,(293767/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 62, 61],⟨areaIndex (4,5,6),false,(694703/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[89, 82, 87, 83, 27],⟨areaIndex (0,4,6),true,(4513/20000)⟩⟩, .regular ⟨.polynomial 3,[89, 80, 87, 81, 27],⟨areaIndex (0,5,7),true,(13741/100000)⟩⟩,
   .regular ⟨.polynomial 4,[93, 62, 90, 72, 25],⟨areaIndex (1,2,5),true,(353109/1000000)⟩⟩, .regular ⟨.polynomial 5,[72, 65, 71, 66, 12],⟨areaIndex (1,3,6),true,(589/6250)⟩⟩,
   .regular ⟨.polynomial 6,[73, 64, 69, 68, 15],⟨areaIndex (1,4,9),true,(311669/1000000)⟩⟩, .regular ⟨.polynomial 7,[68, 65, 0, 67, 14],⟨areaIndex (1,6,9),true,(26549/250000)⟩⟩,
   .regular ⟨.polynomial 8,[97, 52, 87, 76, 18],⟨areaIndex (0,2,9),true,(166997/1000000)⟩⟩, .regular ⟨.polynomial 8,[98, 53, 88, 77, 27],⟨areaIndex (1,2,8),true,(27093/125000)⟩⟩,
   .regular ⟨.polynomial 9,[91, 56, 89, 61, 13],⟨areaIndex (0,2,7),true,(88267/500000)⟩⟩, .regular ⟨.polynomial 10,[63, 57, 62, 60, 14],⟨areaIndex (2,5,7),true,(71783/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(71783/500000)⟩, ⟨areaIndex (0,2,7),true,(88267/500000)⟩, ⟨areaIndex (1,2,8),true,(27093/125000)⟩,
   ⟨areaIndex (0,2,9),true,(166997/1000000)⟩, ⟨areaIndex (1,6,9),true,(26549/250000)⟩, ⟨areaIndex (1,4,9),true,(311669/1000000)⟩,
   ⟨areaIndex (1,3,6),true,(589/6250)⟩, ⟨areaIndex (1,2,5),true,(353109/1000000)⟩, ⟨areaIndex (0,5,7),true,(13741/100000)⟩,
   ⟨areaIndex (0,4,6),true,(4513/20000)⟩, ⟨areaIndex (4,5,6),false,(694703/1000000)⟩, ⟨areaIndex (0,5,9),true,(293767/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[93, 52, 88, 68, 15],⟨areaIndex (0,3,4),true,(28653/200000)⟩⟩, .regular ⟨.polynomial 12,[3, 41, 72, 57, 18],⟨areaIndex (2,5,8),true,(124289/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[96, 43, 85, 72, 28],⟨areaIndex (1,7,9),true,(147113/1000000)⟩⟩, .regular ⟨.polynomial 14,[90, 44, 86, 47, 29],⟨areaIndex (4,7,9),true,(62641/500000)⟩⟩,
   .regular ⟨.polynomial 15,[84, 44, 74, 60, 21],⟨areaIndex (2,5,9),true,(282377/1000000)⟩⟩, .regular ⟨.polynomial 16,[84, 6, 58, 106, 82, 98, 37],⟨areaIndex (1,4,7),true,(137267/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[60, 7, 53, 99, 59, 98, 38],⟨areaIndex (4,6,7),true,(13477/125000)⟩⟩, .regular ⟨.polynomial 18,[57, 95, 49, 6, 56, 96, 35],⟨areaIndex (3,7,8),true,(51563/500000)⟩⟩,
   .regular ⟨.polynomial 19,[57, 95, 48, 7, 56, 96, 36],⟨areaIndex (3,8,9),true,(2323/15625)⟩⟩, .regular ⟨.polynomial 20,[4, 106, 79, 101, 89, 95, 32],⟨areaIndex (0,6,9),true,(136327/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[18, 90, 51, 111, 93, 17, 36],⟨areaIndex (1,2,7),true,(29087/250000)⟩⟩, .regular ⟨.polynomial 22,[52, 111, 94, 89, 22, 88, 31],⟨areaIndex (0,5,7),true,(203199/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(203199/1000000)⟩, ⟨areaIndex (1,2,7),true,(29087/250000)⟩, ⟨areaIndex (0,6,9),true,(136327/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(2323/15625)⟩, ⟨areaIndex (3,7,8),true,(51563/500000)⟩, ⟨areaIndex (4,6,7),true,(13477/125000)⟩,
   ⟨areaIndex (1,4,7),true,(137267/1000000)⟩, ⟨areaIndex (2,5,9),true,(282377/1000000)⟩, ⟨areaIndex (4,7,9),true,(62641/500000)⟩,
   ⟨areaIndex (1,7,9),true,(147113/1000000)⟩, ⟨areaIndex (2,5,8),true,(124289/1000000)⟩, ⟨areaIndex (0,3,4),true,(28653/200000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[50, 112, 94, 89, 95, 88, 32],⟨areaIndex (0,7,8),true,(17129/125000)⟩⟩, .regular ⟨.polynomial 24,[52, 91, 54, 19, 56, 90, 33],⟨areaIndex (5,6,7),true,(154879/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 85, 66, 112, 102, 92, 33],⟨areaIndex (0,3,8),true,(31731/250000)⟩⟩, .regular ⟨.polynomial 26,[115, 78, 92, 108, 111, 83, 39],⟨areaIndex (0,3,7),true,(37611/200000)⟩⟩,
   .regular ⟨.polynomial 27,[114, 75, 86, 108, 27, 97, 49],⟨areaIndex (2,5,6),true,(175461/1000000)⟩⟩, .regular ⟨.polynomial 28,[116, 66, 105, 95, 112, 72, 46],⟨areaIndex (1,4,8),true,(48299/250000)⟩⟩,
   .regular ⟨.polynomial 29,[81, 58, 76, 62, 80, 59, 32],⟨areaIndex (4,7,8),true,(114429/1000000)⟩⟩, .regular ⟨.polynomial 30,[116, 28, 92],⟨areaIndex (0,1,4),true,(8233/20000)⟩⟩,
   .regular ⟨.polynomial 31,[117, 10, 24],⟨areaIndex (0,1,9),true,(335523/1000000)⟩⟩, .regular ⟨.polynomial 32,[5, 104, 67],⟨areaIndex (0,3,9),true,(74811/200000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 105, 63],⟨areaIndex (0,5,9),true,(389199/1000000)⟩⟩, .regular ⟨.polynomial 34,[10, 106, 61],⟨areaIndex (0,8,9),true,(40379/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(40379/125000)⟩, ⟨areaIndex (0,5,9),true,(389199/1000000)⟩, ⟨areaIndex (0,3,9),true,(74811/200000)⟩,
   ⟨areaIndex (0,1,9),true,(335523/1000000)⟩, ⟨areaIndex (0,1,4),true,(8233/20000)⟩, ⟨areaIndex (4,7,8),true,(114429/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(48299/250000)⟩, ⟨areaIndex (2,5,6),true,(175461/1000000)⟩, ⟨areaIndex (0,3,7),true,(37611/200000)⟩,
   ⟨areaIndex (0,3,8),true,(31731/250000)⟩, ⟨areaIndex (5,6,7),true,(154879/1000000)⟩, ⟨areaIndex (0,7,8),true,(17129/125000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[13, 18, 87],⟨areaIndex (1,2,4),true,(69323/200000)⟩⟩, .regular ⟨.polynomial 36,[106, 97, 8],⟨areaIndex (1,2,5),true,(361461/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[103, 23, 72],⟨areaIndex (1,3,9),true,(333113/1000000)⟩⟩, .regular ⟨.polynomial 38,[99, 96, 13],⟨areaIndex (1,5,7),true,(340879/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[91, 88, 21],⟨areaIndex (2,4,6),true,(36727/125000)⟩⟩, .regular ⟨.polynomial 40,[92, 87, 10],⟨areaIndex (2,4,8),true,(300429/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[30, 87, 71],⟨areaIndex (2,5,9),true,(164783/500000)⟩⟩, .regular ⟨.polynomial 42,[80, 23, 73],⟨areaIndex (3,5,7),true,(144563/500000)⟩⟩,
   .regular ⟨.polynomial 43,[81, 23, 72],⟨areaIndex (3,5,9),true,(20917/62500)⟩⟩, .regular ⟨.polynomial 44,[26, 29, 72],⟨areaIndex (4,6,9),true,(163049/500000)⟩⟩,
   .support 45 ⟨areaIndex (0,1,4), areaIndex (0,1,7), areaIndex (0,4,7), (1023/1000)⟩ [14, 68] ⟨areaIndex (0,4,7),true,(112201/500000)⟩, .support 46 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [91, 50] ⟨areaIndex (2,4,9),true,(67507/500000)⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(67507/500000)⟩, ⟨areaIndex (0,4,7),true,(112201/500000)⟩, ⟨areaIndex (4,6,9),true,(163049/500000)⟩,
   ⟨areaIndex (3,5,9),true,(20917/62500)⟩, ⟨areaIndex (3,5,7),true,(144563/500000)⟩, ⟨areaIndex (2,5,9),true,(164783/500000)⟩,
   ⟨areaIndex (2,4,8),true,(300429/1000000)⟩, ⟨areaIndex (2,4,6),true,(36727/125000)⟩, ⟨areaIndex (1,5,7),true,(340879/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(333113/1000000)⟩, ⟨areaIndex (1,2,5),true,(361461/1000000)⟩, ⟨areaIndex (1,2,4),true,(69323/200000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,0,4, true⟩,[73, 117, 128, 133, 16, 129],⟨areaIndex (0,4,6),true,(5917/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,2,3, true⟩,[74, 118, 129, 134, 69, 62],⟨areaIndex (2,3,6),false,(639077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,2,4, true⟩,[75, 119, 130, 135, 69, 62],⟨areaIndex (2,4,6),false,(659811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,3,4, false⟩,[76, 120, 131, 136, 38, 118, 107],⟨areaIndex (3,4,6),true,(133949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,4,5, false⟩,[77, 121, 132, 137, 130, 114, 104],⟨areaIndex (4,5,6),true,(456673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,4,8, false⟩,[78, 122, 133, 138, 129, 23, 11],⟨areaIndex (4,6,8),true,(158851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[79, 123, 134, 139, 30, 14, 42],⟨areaIndex (5,6,7),true,(198569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,8, true⟩,[80, 124, 135, 140, 127, 114, 41],⟨areaIndex (5,6,8),true,(66317/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,9, true⟩,[81, 125, 136, 141, 21, 114, 13],⟨areaIndex (5,6,9),true,(420343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[82, 126, 137, 142, 128, 42, 102],⟨areaIndex (6,7,9),true,(104583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 6,2,9, false⟩,[82, 119, 9, 143, 49, 126, 10],⟨areaIndex (2,6,9),true,(54349/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[75, 92, 131, 135, 148, 22, 21],⟨areaIndex (1,2,8),true,(76191/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(76191/250000)⟩, ⟨areaIndex (2,6,9),true,(54349/500000)⟩, ⟨areaIndex (6,7,9),true,(104583/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(420343/1000000)⟩, ⟨areaIndex (5,6,8),true,(66317/500000)⟩, ⟨areaIndex (5,6,7),true,(198569/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(158851/1000000)⟩, ⟨areaIndex (4,5,6),true,(456673/1000000)⟩, ⟨areaIndex (3,4,6),true,(133949/1000000)⟩,
   ⟨areaIndex (2,4,6),false,(659811/1000000)⟩, ⟨areaIndex (2,3,6),false,(639077/1000000)⟩, ⟨areaIndex (0,4,6),true,(5917/25000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[76, 93, 132, 136, 144, 42, 20],⟨areaIndex (1,7,8),true,(98277/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[77, 94, 133, 137, 27, 100, 16],⟨areaIndex (3,8,9),true,(182739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,6, true⟩,[77, 46, 133, 15, 142, 21, 3],⟨areaIndex (2,6,7),true,(119369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,0,1, true⟩,[77, 92, 134, 39, 86, 84],⟨areaIndex (0,1,7),false,(437043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[78, 93, 135, 40, 153, 26, 132],⟨areaIndex (1,2,7),true,(10107/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[79, 94, 136, 41, 151, 71],⟨areaIndex (1,5,7),false,(125011/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[80, 95, 137, 42, 33, 124],⟨areaIndex (1,7,9),true,(155659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[81, 96, 138, 43, 54, 110, 106],⟨areaIndex (3,4,7),true,(100599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[81, 122, 133, 3, 36, 149, 55],⟨areaIndex (0,4,7),true,(51679/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[81, 120, 51, 4, 30, 122, 108],⟨areaIndex (3,7,9),true,(12361/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[78, 0, 3, 135, 153, 43, 34],⟨areaIndex (0,7,8),true,(83041/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[79, 1, 4, 136, 132, 19, 25],⟨areaIndex (4,6,7),true,(33849/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(33849/250000)⟩, ⟨areaIndex (0,7,8),true,(83041/500000)⟩, ⟨areaIndex (3,7,9),true,(12361/100000)⟩,
   ⟨areaIndex (0,4,7),true,(51679/200000)⟩, ⟨areaIndex (3,4,7),true,(100599/1000000)⟩, ⟨areaIndex (1,7,9),true,(155659/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(125011/200000)⟩, ⟨areaIndex (1,2,7),true,(10107/62500)⟩, ⟨areaIndex (0,1,7),false,(437043/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(119369/1000000)⟩, ⟨areaIndex (3,8,9),true,(182739/1000000)⟩, ⟨areaIndex (1,7,8),true,(98277/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[79, 19, 132, 133, 137, 4, 28],⟨areaIndex (3,6,7),true,(7157/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[7, 18, 130, 133, 131, 6],⟨areaIndex (1,6,9),true,(63209/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[8, 19, 131, 134, 142, 31, 119],⟨areaIndex (2,6,9),true,(128197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[80, 101, 8, 14, 142, 115, 114],⟨areaIndex (3,4,7),true,(25547/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[26, 3, 13, 130, 34, 116, 22],⟨areaIndex (4,7,8),true,(559/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,6, false⟩,[81, 110, 63, 35, 157, 28, 151],⟨areaIndex (0,6,8),true,(28319/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,6, false⟩,[81, 1, 124, 129, 158, 29, 0],⟨areaIndex (0,6,7),true,(121881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[82, 2, 125, 130, 131, 65],⟨areaIndex (2,5,7),true,(9009/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[83, 3, 126, 131, 84, 80],⟨areaIndex (4,5,7),false,(38203/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,6, false⟩,[82, 107, 126, 127, 52, 25, 24],⟨areaIndex (5,6,7),true,(20591/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[80, 26, 28, 115, 6, 38, 9],⟨areaIndex (3,7,8),true,(146583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,6, false⟩,[2, 113, 6, 116, 34, 157, 4],⟨areaIndex (0,6,8),true,(59627/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(59627/500000)⟩, ⟨areaIndex (3,7,8),true,(146583/1000000)⟩, ⟨areaIndex (5,6,7),true,(20591/100000)⟩,
   ⟨areaIndex (4,5,7),false,(38203/62500)⟩, ⟨areaIndex (2,5,7),true,(9009/62500)⟩, ⟨areaIndex (0,6,7),true,(121881/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(28319/250000)⟩, ⟨areaIndex (4,7,8),true,(559/4000)⟩, ⟨areaIndex (3,4,7),true,(25547/250000)⟩,
   ⟨areaIndex (2,6,9),true,(128197/1000000)⟩, ⟨areaIndex (1,6,9),true,(63209/500000)⟩, ⟨areaIndex (3,6,7),true,(7157/62500)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[3, 114, 7, 117, 136, 4],⟨areaIndex (2,5,8),true,(127521/1000000)⟩⟩, .regular ⟨.polynomial 47,[142, 27],⟨areaIndex (1,5,9),true,(704433/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[171, 37, 147],⟨areaIndex (0,1,4),true,(10567/25000)⟩⟩, .regular ⟨.polynomial 49,[172, 8, 144],⟨areaIndex (0,1,7),true,(307881/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[173, 66, 14],⟨areaIndex (0,1,9),true,(71149/200000)⟩⟩, .regular ⟨.polynomial 51,[20, 160, 73],⟨areaIndex (0,4,9),true,(476677/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[19, 161, 116],⟨areaIndex (0,8,9),true,(176041/500000)⟩⟩, .regular ⟨.polynomial 53,[151, 148, 9],⟨areaIndex (1,5,7),true,(39191/100000)⟩⟩,
   .regular ⟨.polynomial 54,[143, 29, 20],⟨areaIndex (2,4,6),true,(69553/200000)⟩⟩, .regular ⟨.polynomial 55,[144, 139, 16],⟨areaIndex (2,4,8),true,(1303/4000)⟩⟩,
   .regular ⟨.polynomial 56,[14, 139, 123],⟨areaIndex (2,5,9),true,(10317/31250)⟩⟩, .regular ⟨.polynomial 57,[132, 12, 125],⟨areaIndex (3,5,7),true,(332583/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(332583/1000000)⟩, ⟨areaIndex (2,5,9),true,(10317/31250)⟩, ⟨areaIndex (2,4,8),true,(1303/4000)⟩,
   ⟨areaIndex (2,4,6),true,(69553/200000)⟩, ⟨areaIndex (1,5,7),true,(39191/100000)⟩, ⟨areaIndex (0,8,9),true,(176041/500000)⟩,
   ⟨areaIndex (0,4,9),true,(476677/1000000)⟩, ⟨areaIndex (0,1,9),true,(71149/200000)⟩, ⟨areaIndex (0,1,7),true,(307881/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(10567/25000)⟩, ⟨areaIndex (1,5,9),true,(704433/1000000)⟩, ⟨areaIndex (2,5,8),true,(127521/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 58,[133, 34, 124],⟨areaIndex (3,5,9),true,(368739/1000000)⟩⟩, .regular ⟨.polynomial 2,[10, 177, 182, 178, 122],⟨areaIndex (0,4,6),true,(239041/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[187, 155, 183, 33, 34],⟨areaIndex (1,2,6),true,(4689/50000)⟩⟩, .regular ⟨.polynomial 60,[159, 32, 13, 156, 33],⟨areaIndex (1,6,9),true,(12797/100000)⟩⟩,
   .regular ⟨.polynomial 10,[152, 146, 151, 15, 103],⟨areaIndex (2,5,7),true,(144713/1000000)⟩⟩, .regular ⟨.polynomial 12,[41, 129, 160, 145, 106],⟨areaIndex (2,5,8),true,(33929/250000)⟩⟩,
   .regular ⟨.polynomial 13,[13, 131, 173, 16, 116],⟨areaIndex (1,7,9),true,(80147/500000)⟩⟩, .regular ⟨.polynomial 14,[13, 132, 174, 135, 117],⟨areaIndex (4,7,9),true,(65131/500000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 189, 18, 184, 172, 178, 115],⟨areaIndex (0,6,9),true,(71873/500000)⟩⟩, .regular ⟨.polynomial 61,[45, 176, 149, 17, 173, 34, 110],⟨areaIndex (0,2,7),true,(45261/250000)⟩⟩,
   .regular ⟨.polynomial 22,[135, 194, 177, 172, 71, 171, 114],⟨areaIndex (0,5,7),true,(54153/250000)⟩⟩, .regular ⟨.polynomial 62,[163, 19, 94, 42, 188, 172, 127],⟨areaIndex (1,4,7),true,(143059/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(143059/1000000)⟩, ⟨areaIndex (0,5,7),true,(54153/250000)⟩, ⟨areaIndex (0,2,7),true,(45261/250000)⟩,
   ⟨areaIndex (0,6,9),true,(71873/500000)⟩, ⟨areaIndex (4,7,9),true,(65131/500000)⟩, ⟨areaIndex (1,7,9),true,(80147/500000)⟩,
   ⟨areaIndex (2,5,8),true,(33929/250000)⟩, ⟨areaIndex (2,5,7),true,(144713/1000000)⟩, ⟨areaIndex (1,6,9),true,(12797/100000)⟩,
   ⟨areaIndex (1,2,6),true,(4689/50000)⟩, ⟨areaIndex (0,4,6),true,(239041/1000000)⟩, ⟨areaIndex (3,5,9),true,(368739/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 27,[194, 33, 22, 188, 73, 9, 129],⟨areaIndex (2,5,6),true,(198893/1000000)⟩⟩, .regular ⟨.polynomial 63,[197, 138, 174, 74, 21, 12, 115],⟨areaIndex (0,3,7),true,(20639/100000)⟩⟩,
   .regular ⟨.polynomial 64,[195, 190, 11],⟨areaIndex (0,1,2),true,(13989/50000)⟩⟩, .regular ⟨.polynomial 30,[196, 13, 172],⟨areaIndex (0,1,4),true,(425041/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[197, 7, 12],⟨areaIndex (0,1,9),true,(91179/250000)⟩⟩, .regular ⟨.polynomial 32,[3, 184, 43],⟨areaIndex (0,3,9),true,(423/1000)⟩⟩,
   .regular ⟨.polynomial 65,[45, 185, 10],⟨areaIndex (0,4,9),true,(481657/1000000)⟩⟩, .regular ⟨.polynomial 33,[8, 186, 144],⟨areaIndex (0,5,9),true,(100653/250000)⟩⟩,
   .regular ⟨.polynomial 35,[51, 8, 167],⟨areaIndex (1,2,4),true,(397771/1000000)⟩⟩, .regular ⟨.polynomial 36,[18, 177, 8],⟨areaIndex (1,2,5),true,(385673/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[183, 15, 48],⟨areaIndex (1,3,9),true,(47113/125000)⟩⟩, .regular ⟨.polynomial 41,[18, 164, 148],⟨areaIndex (2,5,9),true,(330713/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(330713/1000000)⟩, ⟨areaIndex (1,3,9),true,(47113/125000)⟩, ⟨areaIndex (1,2,5),true,(385673/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(397771/1000000)⟩, ⟨areaIndex (0,5,9),true,(100653/250000)⟩, ⟨areaIndex (0,4,9),true,(481657/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(423/1000)⟩, ⟨areaIndex (0,1,9),true,(91179/250000)⟩, ⟨areaIndex (0,1,4),true,(425041/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(13989/50000)⟩, ⟨areaIndex (0,3,7),true,(20639/100000)⟩, ⟨areaIndex (2,5,6),true,(198893/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 44,[48, 16, 62],⟨areaIndex (4,6,9),true,(370241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,4, true⟩,[146, 22, 201, 206, 9, 202],⟨areaIndex (0,4,6),true,(239547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,3,4, false⟩,[147, 23, 202, 207, 109, 189, 178],⟨areaIndex (3,4,6),true,(16749/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[148, 24, 203, 208, 16, 31, 22],⟨areaIndex (5,6,7),true,(213149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,9, true⟩,[149, 25, 204, 209, 8, 38, 4],⟨areaIndex (5,6,9),true,(426233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[150, 26, 205, 210, 196, 22, 170],⟨areaIndex (6,7,9),true,(21481/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[62, 183, 47, 211, 15, 61],⟨areaIndex (1,2,6),true,(46973/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,5,8, true⟩,[63, 184, 48, 212, 199, 186, 157],⟨areaIndex (5,6,8),true,(33977/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[148, 182, 18, 22, 204, 34, 168],⟨areaIndex (4,7,8),true,(5929/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[145, 162, 201, 205, 18, 12, 11],⟨areaIndex (1,2,8),true,(63643/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[146, 163, 202, 206, 20, 54, 34],⟨areaIndex (3,7,8),true,(15963/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[147, 164, 203, 207, 17, 170, 34],⟨areaIndex (3,8,9),true,(196991/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(196991/1000000)⟩, ⟨areaIndex (3,7,8),true,(15963/100000)⟩, ⟨areaIndex (1,2,8),true,(63643/200000)⟩,
   ⟨areaIndex (4,7,8),true,(5929/40000)⟩, ⟨areaIndex (5,6,8),true,(33977/250000)⟩, ⟨areaIndex (1,2,6),true,(46973/500000)⟩,
   ⟨areaIndex (6,7,9),true,(21481/200000)⟩, ⟨areaIndex (5,6,9),true,(426233/1000000)⟩, ⟨areaIndex (5,6,7),true,(213149/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(16749/125000)⟩, ⟨areaIndex (0,4,6),true,(239547/1000000)⟩, ⟨areaIndex (4,6,9),true,(370241/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,2,6, true⟩,[147, 28, 203, 63, 212, 39, 57],⟨areaIndex (2,6,7),true,(131949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[147, 162, 204, 26, 22, 15, 201],⟨areaIndex (1,2,7),true,(165491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[148, 163, 205, 27, 21, 48],⟨areaIndex (1,7,9),true,(3233/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[149, 164, 206, 28, 20, 167],⟨areaIndex (4,7,9),true,(26203/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[149, 190, 201, 2, 24, 217, 123],⟨areaIndex (0,4,7),true,(260277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[149, 188, 29, 3, 18, 190, 176],⟨areaIndex (3,7,9),true,(16149/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[146, 0, 3, 203, 221, 111, 47],⟨areaIndex (0,7,8),true,(170689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[147, 1, 4, 204, 200, 16, 18],⟨areaIndex (4,6,7),true,(70991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[74, 16, 197, 200, 54, 5],⟨areaIndex (1,6,9),true,(128861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[75, 17, 198, 201, 209, 21, 186],⟨areaIndex (2,6,9),true,(8023/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,6, false⟩,[145, 13, 188, 193, 222, 20, 58],⟨areaIndex (0,6,7),true,(123439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[146, 14, 189, 194, 195, 41],⟨areaIndex (2,5,7),true,(146157/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(146157/1000000)⟩, ⟨areaIndex (0,6,7),true,(123439/1000000)⟩, ⟨areaIndex (2,6,9),true,(8023/62500)⟩,
   ⟨areaIndex (1,6,9),true,(128861/1000000)⟩, ⟨areaIndex (4,6,7),true,(70991/500000)⟩, ⟨areaIndex (0,7,8),true,(170689/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(16149/125000)⟩, ⟨areaIndex (0,4,7),true,(260277/1000000)⟩, ⟨areaIndex (4,7,9),true,(26203/200000)⟩,
   ⟨areaIndex (1,7,9),true,(3233/20000)⟩, ⟨areaIndex (1,2,7),true,(165491/1000000)⟩, ⟨areaIndex (2,6,7),true,(131949/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,5,6, false⟩,[145, 170, 189, 190, 35, 16, 19],⟨areaIndex (5,6,7),true,(214233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,6, false⟩,[64, 175, 16, 178, 23, 219, 2],⟨areaIndex (0,6,8),true,(14991/125000)⟩⟩,
   .regular ⟨.polynomial 47,[203, 20],⟨areaIndex (1,5,9),true,(141451/200000)⟩⟩, .regular ⟨.polynomial 66,[232, 227, 20],⟨areaIndex (0,1,2),true,(139973/500000)⟩⟩,
   .regular ⟨.polynomial 48,[233, 26, 209],⟨areaIndex (0,1,4),true,(425547/1000000)⟩⟩, .regular ⟨.polynomial 49,[234, 6, 206],⟨areaIndex (0,1,7),true,(309439/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[235, 45, 9],⟨areaIndex (0,1,9),true,(365607/1000000)⟩⟩, .regular ⟨.polynomial 51,[14, 222, 15],⟨areaIndex (0,4,9),true,(121073/250000)⟩⟩,
   .regular ⟨.polynomial 52,[13, 223, 178],⟨areaIndex (0,8,9),true,(356689/1000000)⟩⟩, .regular ⟨.polynomial 67,[19, 45, 204],⟨areaIndex (1,2,4),true,(8031/20000)⟩⟩,
   .regular ⟨.polynomial 53,[214, 211, 9],⟨areaIndex (1,5,7),true,(400233/1000000)⟩⟩, .regular ⟨.polynomial 54,[206, 22, 15],⟨areaIndex (2,4,6),true,(366931/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(366931/1000000)⟩, ⟨areaIndex (1,5,7),true,(400233/1000000)⟩, ⟨areaIndex (1,2,4),true,(8031/20000)⟩,
   ⟨areaIndex (0,8,9),true,(356689/1000000)⟩, ⟨areaIndex (0,4,9),true,(121073/250000)⟩, ⟨areaIndex (0,1,9),true,(365607/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(309439/1000000)⟩, ⟨areaIndex (0,1,4),true,(425547/1000000)⟩, ⟨areaIndex (0,1,2),true,(139973/500000)⟩,
   ⟨areaIndex (1,5,9),true,(141451/200000)⟩, ⟨areaIndex (0,6,8),true,(14991/125000)⟩, ⟨areaIndex (5,6,7),true,(214233/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 55,[207, 202, 27],⟨areaIndex (2,4,8),true,(13369/40000)⟩⟩, .regular ⟨.polynomial 56,[13, 202, 186],⟨areaIndex (2,5,9),true,(332157/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[195, 27, 188],⟨areaIndex (3,5,7),true,(34563/100000)⟩⟩, .regular ⟨.polynomial 58,[196, 27, 187],⟨areaIndex (3,5,9),true,(382991/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 240, 245, 241, 185],⟨areaIndex (0,4,6),true,(47931/200000)⟩⟩, .regular ⟨.polynomial 59,[13, 218, 246, 27, 97],⟨areaIndex (1,2,6),true,(47393/500000)⟩⟩,
   .regular ⟨.polynomial 60,[222, 27, 15, 219, 96],⟨areaIndex (1,6,9),true,(129281/1000000)⟩⟩, .regular ⟨.polynomial 68,[219, 19, 218, 214, 167],⟨areaIndex (2,3,7),true,(46541/500000)⟩⟩,
   .regular ⟨.polynomial 69,[15, 7, 240, 10, 183],⟨areaIndex (1,4,8),true,(25487/125000)⟩⟩, .regular ⟨.polynomial 12,[35, 193, 224, 209, 170],⟨areaIndex (2,5,8),true,(137463/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[15, 195, 237, 19, 180],⟨areaIndex (1,7,9),true,(40553/250000)⟩⟩, .regular ⟨.polynomial 14,[15, 196, 238, 199, 181],⟨areaIndex (4,7,9),true,(131413/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(131413/1000000)⟩, ⟨areaIndex (1,7,9),true,(40553/250000)⟩, ⟨areaIndex (2,5,8),true,(137463/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(25487/125000)⟩, ⟨areaIndex (2,3,7),true,(46541/500000)⟩, ⟨areaIndex (1,6,9),true,(129281/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(47393/500000)⟩, ⟨areaIndex (0,4,6),true,(47931/200000)⟩, ⟨areaIndex (3,5,9),true,(382991/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(34563/100000)⟩, ⟨areaIndex (2,5,9),true,(332157/1000000)⟩, ⟨areaIndex (2,4,8),true,(13369/40000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 20,[10, 253, 21, 248, 236, 242, 179],⟨areaIndex (0,6,9),true,(72181/500000)⟩⟩, .regular ⟨.polynomial 61,[39, 240, 213, 19, 237, 30, 174],⟨areaIndex (0,2,7),true,(45999/250000)⟩⟩,
   .regular ⟨.polynomial 22,[199, 258, 241, 236, 54, 235, 178],⟨areaIndex (0,5,7),true,(218497/1000000)⟩⟩, .regular ⟨.polynomial 62,[227, 21, 158, 37, 252, 236, 191],⟨areaIndex (1,4,7),true,(28779/200000)⟩⟩,
   .regular ⟨.polynomial 27,[258, 30, 25, 252, 56, 10, 193],⟨areaIndex (2,5,6),true,(202281/1000000)⟩⟩, .regular ⟨.polynomial 63,[261, 202, 238, 57, 23, 13, 179],⟨areaIndex (0,3,7),true,(213193/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[259, 254, 12],⟨areaIndex (0,1,2),true,(140393/500000)⟩⟩, .regular ⟨.polynomial 30,[260, 14, 236],⟨areaIndex (0,1,4),true,(85131/200000)⟩⟩,
   .regular ⟨.polynomial 31,[261, 7, 13],⟨areaIndex (0,1,9),true,(366643/1000000)⟩⟩, .regular ⟨.polynomial 65,[40, 248, 9],⟨areaIndex (0,4,9),true,(48469/100000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 249, 207],⟨areaIndex (0,5,9),true,(404497/1000000)⟩⟩, .regular ⟨.polynomial 35,[45, 7, 230],⟨areaIndex (1,2,4),true,(201193/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(201193/500000)⟩, ⟨areaIndex (0,5,9),true,(404497/1000000)⟩, ⟨areaIndex (0,4,9),true,(48469/100000)⟩,
   ⟨areaIndex (0,1,9),true,(366643/1000000)⟩, ⟨areaIndex (0,1,4),true,(85131/200000)⟩, ⟨areaIndex (0,1,2),true,(140393/500000)⟩,
   ⟨areaIndex (0,3,7),true,(213193/1000000)⟩, ⟨areaIndex (2,5,6),true,(202281/1000000)⟩, ⟨areaIndex (1,4,7),true,(28779/200000)⟩,
   ⟨areaIndex (0,5,7),true,(218497/1000000)⟩, ⟨areaIndex (0,2,7),true,(45999/250000)⟩, ⟨areaIndex (0,6,9),true,(72181/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 36,[18, 240, 7],⟨areaIndex (1,2,5),true,(390067/1000000)⟩⟩, .regular ⟨.polynomial 37,[246, 14, 43],⟨areaIndex (1,3,9),true,(96101/250000)⟩⟩,
   .regular ⟨.polynomial 44,[42, 14, 56],⟨areaIndex (4,6,9),true,(238/625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,4, true⟩,[208, 21, 263, 268, 7, 264],⟨areaIndex (0,4,6),true,(119839/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,3,4, false⟩,[209, 22, 264, 269, 171, 251, 240],⟨areaIndex (3,4,6),true,(134047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,4,8, false⟩,[210, 23, 265, 270, 261, 20, 28],⟨areaIndex (4,6,8),true,(21047/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[211, 24, 266, 271, 15, 31, 42],⟨areaIndex (5,6,7),true,(27041/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[212, 25, 267, 272, 258, 20, 232],⟨areaIndex (6,7,9),true,(21563/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[124, 245, 45, 273, 13, 54],⟨areaIndex (1,2,6),true,(23741/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,5,8, true⟩,[125, 246, 46, 274, 261, 248, 219],⟨areaIndex (5,6,8),true,(136457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[210, 26, 16, 20, 266, 33, 230],⟨areaIndex (4,7,8),true,(76061/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[207, 224, 263, 267, 16, 11, 10],⟨areaIndex (1,2,8),true,(160211/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(160211/500000)⟩, ⟨areaIndex (4,7,8),true,(76061/500000)⟩, ⟨areaIndex (5,6,8),true,(136457/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(23741/250000)⟩, ⟨areaIndex (6,7,9),true,(21563/200000)⟩, ⟨areaIndex (5,6,7),true,(27041/125000)⟩,
   ⟨areaIndex (4,6,8),true,(21047/125000)⟩, ⟨areaIndex (3,4,6),true,(134047/1000000)⟩, ⟨areaIndex (0,4,6),true,(119839/500000)⟩,
   ⟨areaIndex (4,6,9),true,(238/625)⟩, ⟨areaIndex (1,3,9),true,(96101/250000)⟩, ⟨areaIndex (1,2,5),true,(390067/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,2,6, true⟩,[207, 24, 263, 55, 272, 36, 50],⟨areaIndex (2,6,7),true,(67099/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[207, 222, 264, 22, 18, 12, 261],⟨areaIndex (1,2,7),true,(166307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[208, 223, 265, 23, 17, 47],⟨areaIndex (1,7,9),true,(2537/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[209, 224, 266, 24, 17, 227],⟨areaIndex (4,7,9),true,(65737/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[208, 247, 24, 2, 14, 249, 235],⟨areaIndex (3,7,9),true,(32537/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[205, 0, 2, 262, 280, 170, 44],⟨areaIndex (0,7,8),true,(85713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[206, 1, 3, 263, 259, 13, 15],⟨areaIndex (4,6,7),true,(35881/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[206, 146, 259, 260, 264, 123, 40],⟨areaIndex (3,6,7),true,(120647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[134, 13, 257, 260, 53, 5],⟨areaIndex (1,6,9),true,(32347/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[135, 14, 258, 261, 269, 43, 246],⟨areaIndex (2,6,9),true,(128583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,4, true⟩,[152, 2, 9, 38, 283, 189, 18],⟨areaIndex (0,4,7),true,(261277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[207, 236, 37, 46, 256, 242, 43],⟨areaIndex (3,8,9),true,(4061/20000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(4061/20000)⟩, ⟨areaIndex (0,4,7),true,(261277/1000000)⟩, ⟨areaIndex (2,6,9),true,(128583/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(32347/250000)⟩, ⟨areaIndex (3,6,7),true,(120647/1000000)⟩, ⟨areaIndex (4,6,7),true,(35881/250000)⟩,
   ⟨areaIndex (0,7,8),true,(85713/500000)⟩, ⟨areaIndex (3,7,9),true,(32537/250000)⟩, ⟨areaIndex (4,7,9),true,(65737/500000)⟩,
   ⟨areaIndex (1,7,9),true,(2537/15625)⟩, ⟨areaIndex (1,2,7),true,(166307/1000000)⟩, ⟨areaIndex (2,6,7),true,(67099/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,0,6, false⟩,[207, 13, 250, 255, 284, 20, 58],⟨areaIndex (0,6,7),true,(123581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[208, 14, 251, 256, 257, 39],⟨areaIndex (2,5,7),true,(29293/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[204, 16, 20, 239, 130, 47, 6],⟨areaIndex (3,7,8),true,(81831/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,6, false⟩,[126, 237, 16, 240, 23, 281, 2],⟨areaIndex (0,6,8),true,(119969/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[265, 20],⟨areaIndex (1,5,9),true,(141533/200000)⟩⟩, .regular ⟨.polynomial 66,[294, 289, 20],⟨areaIndex (0,1,2),true,(70241/250000)⟩⟩,
   .regular ⟨.polynomial 48,[295, 26, 271],⟨areaIndex (0,1,4),true,(212839/500000)⟩⟩, .regular ⟨.polynomial 49,[296, 6, 268],⟨areaIndex (0,1,7),true,(309581/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[297, 43, 11],⟨areaIndex (0,1,9),true,(1467/4000)⟩⟩, .regular ⟨.polynomial 51,[10, 284, 17],⟨areaIndex (0,4,9),true,(485751/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[16, 285, 240],⟨areaIndex (0,8,9),true,(178713/500000)⟩⟩, .regular ⟨.polynomial 67,[21, 43, 266],⟨areaIndex (1,2,4),true,(201601/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(201601/500000)⟩, ⟨areaIndex (0,8,9),true,(178713/500000)⟩, ⟨areaIndex (0,4,9),true,(485751/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(1467/4000)⟩, ⟨areaIndex (0,1,7),true,(309581/1000000)⟩, ⟨areaIndex (0,1,4),true,(212839/500000)⟩,
   ⟨areaIndex (0,1,2),true,(70241/250000)⟩, ⟨areaIndex (1,5,9),true,(141533/200000)⟩, ⟨areaIndex (0,6,8),true,(119969/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(81831/500000)⟩, ⟨areaIndex (2,5,7),true,(29293/200000)⟩, ⟨areaIndex (0,6,7),true,(123581/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 53,[276, 273, 29],⟨areaIndex (1,5,7),true,(50291/125000)⟩⟩, .regular ⟨.polynomial 54,[268, 24, 18],⟨areaIndex (2,4,6),true,(185361/500000)⟩⟩,
   .regular ⟨.polynomial 55,[269, 264, 27],⟨areaIndex (2,4,8),true,(169061/500000)⟩⟩, .regular ⟨.polynomial 56,[13, 264, 248],⟨areaIndex (2,5,9),true,(66493/200000)⟩⟩,
   .regular ⟨.polynomial 57,[257, 13, 250],⟨areaIndex (3,5,7),true,(174831/500000)⟩⟩, .regular ⟨.polynomial 58,[258, 17, 249],⟨areaIndex (3,5,9),true,(7781/20000)⟩⟩,
   .regular ⟨.polynomial 70,[22, 25, 34],⟨areaIndex (3,6,9),true,(35861/100000)⟩⟩, .regular ⟨.polynomial 2,[12, 303, 308, 304, 248],⟨areaIndex (0,4,6),true,(239683/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[14, 281, 309, 30, 160],⟨areaIndex (1,2,6),true,(11897/125000)⟩⟩, .regular ⟨.polynomial 60,[285, 30, 16, 282, 159],⟨areaIndex (1,6,9),true,(129449/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[282, 20, 281, 277, 230],⟨areaIndex (2,3,7),true,(23281/250000)⟩⟩, .regular ⟨.polynomial 69,[16, 8, 303, 11, 246],⟨areaIndex (1,4,8),true,(51501/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(51501/250000)⟩, ⟨areaIndex (2,3,7),true,(23281/250000)⟩, ⟨areaIndex (1,6,9),true,(129449/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(11897/125000)⟩, ⟨areaIndex (0,4,6),true,(239683/1000000)⟩, ⟨areaIndex (3,6,9),true,(35861/100000)⟩,
   ⟨areaIndex (3,5,9),true,(7781/20000)⟩, ⟨areaIndex (3,5,7),true,(174831/500000)⟩, ⟨areaIndex (2,5,9),true,(66493/200000)⟩,
   ⟨areaIndex (2,4,8),true,(169061/500000)⟩, ⟨areaIndex (2,4,6),true,(185361/500000)⟩, ⟨areaIndex (1,5,7),true,(50291/125000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 12,[36, 256, 287, 272, 233],⟨areaIndex (2,5,8),true,(137749/1000000)⟩⟩, .regular ⟨.polynomial 13,[16, 258, 300, 20, 243],⟨areaIndex (1,7,9),true,(162447/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[16, 259, 301, 262, 244],⟨areaIndex (4,7,9),true,(65817/500000)⟩⟩, .regular ⟨.polynomial 20,[11, 316, 22, 311, 299, 305, 242],⟨areaIndex (0,6,9),true,(72227/500000)⟩⟩,
   .regular ⟨.polynomial 61,[40, 303, 276, 20, 300, 34, 237],⟨areaIndex (0,2,7),true,(184433/1000000)⟩⟩, .regular ⟨.polynomial 22,[262, 321, 304, 299, 54, 298, 241],⟨areaIndex (0,5,7),true,(109381/500000)⟩⟩,
   .regular ⟨.polynomial 62,[290, 22, 221, 40, 315, 299, 254],⟨areaIndex (1,4,7),true,(144049/1000000)⟩⟩, .regular ⟨.polynomial 27,[321, 33, 26, 315, 56, 10, 256],⟨areaIndex (2,5,6),true,(20297/100000)⟩⟩,
   .regular ⟨.polynomial 63,[324, 265, 301, 57, 24, 14, 242],⟨areaIndex (0,3,7),true,(215491/1000000)⟩⟩, .regular ⟨.polynomial 64,[322, 317, 12],⟨areaIndex (0,1,2),true,(35147/125000)⟩⟩,
   .regular ⟨.polynomial 30,[323, 14, 299],⟨areaIndex (0,1,4),true,(425683/1000000)⟩⟩, .regular ⟨.polynomial 31,[324, 7, 13],⟨areaIndex (0,1,9),true,(366903/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(366903/1000000)⟩, ⟨areaIndex (0,1,4),true,(425683/1000000)⟩, ⟨areaIndex (0,1,2),true,(35147/125000)⟩,
   ⟨areaIndex (0,3,7),true,(215491/1000000)⟩, ⟨areaIndex (2,5,6),true,(20297/100000)⟩, ⟨areaIndex (1,4,7),true,(144049/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(109381/500000)⟩, ⟨areaIndex (0,2,7),true,(184433/1000000)⟩, ⟨areaIndex (0,6,9),true,(72227/500000)⟩,
   ⟨areaIndex (4,7,9),true,(65817/500000)⟩, ⟨areaIndex (1,7,9),true,(162447/1000000)⟩, ⟨areaIndex (2,5,8),true,(137749/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 65,[37, 311, 9],⟨areaIndex (0,4,9),true,(485911/1000000)⟩⟩, .regular ⟨.polynomial 33,[7, 312, 270],⟨areaIndex (0,5,9),true,(202381/500000)⟩⟩,
   .regular ⟨.polynomial 35,[48, 7, 293],⟨areaIndex (1,2,4),true,(100839/250000)⟩⟩, .regular ⟨.polynomial 36,[18, 303, 7],⟨areaIndex (1,2,5),true,(195573/500000)⟩⟩,
   .regular ⟨.polynomial 37,[309, 14, 47],⟨areaIndex (1,3,9),true,(77119/200000)⟩⟩, .regular ⟨.polynomial 44,[46, 14, 57],⟨areaIndex (4,6,9),true,(382973/1000000)⟩⟩,
   .support 71 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [27, 247] ⟨areaIndex (4,8,9),true,(199467/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,4, true⟩,[272, 22, 327, 332, 8, 328],⟨areaIndex (0,4,6),true,(59921/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,3,4, false⟩,[273, 23, 328, 333, 235, 315, 304],⟨areaIndex (3,4,6),true,(134069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,4,8, false⟩,[274, 24, 329, 334, 325, 21, 30],⟨areaIndex (4,6,8),true,(84831/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[275, 25, 330, 335, 16, 33, 44],⟨areaIndex (5,6,7),true,(108537/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[276, 26, 331, 336, 322, 21, 296],⟨areaIndex (6,7,9),true,(53933/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (6,7,9),true,(53933/500000)⟩, ⟨areaIndex (5,6,7),true,(108537/500000)⟩, ⟨areaIndex (4,6,8),true,(84831/500000)⟩,
   ⟨areaIndex (3,4,6),true,(134069/1000000)⟩, ⟨areaIndex (0,4,6),true,(59921/250000)⟩, ⟨areaIndex (4,8,9),true,(199467/1000000)⟩,
   ⟨areaIndex (4,6,9),true,(382973/1000000)⟩, ⟨areaIndex (1,3,9),true,(77119/200000)⟩, ⟨areaIndex (1,2,5),true,(195573/500000)⟩,
   ⟨areaIndex (1,2,4),true,(100839/250000)⟩, ⟨areaIndex (0,5,9),true,(202381/500000)⟩, ⟨areaIndex (0,4,9),true,(485911/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[188, 309, 47, 337, 14, 58],⟨areaIndex (1,2,6),true,(95221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,5,8, true⟩,[189, 310, 48, 338, 325, 312, 283],⟨areaIndex (5,6,8),true,(136507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[274, 27, 17, 21, 330, 35, 294],⟨areaIndex (4,7,8),true,(6149/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[271, 288, 327, 331, 17, 12, 11],⟨areaIndex (1,2,8),true,(32103/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,6, true⟩,[271, 25, 327, 53, 336, 38, 54],⟨areaIndex (2,6,7),true,(5389/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[271, 286, 328, 23, 19, 13, 325],⟨areaIndex (1,2,7),true,(166529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[272, 287, 329, 24, 18, 49],⟨areaIndex (1,7,9),true,(16247/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[273, 288, 330, 25, 18, 291],⟨areaIndex (4,7,9),true,(65829/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[272, 311, 25, 2, 15, 313, 299],⟨areaIndex (3,7,9),true,(1303/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[269, 0, 2, 326, 344, 234, 46],⟨areaIndex (0,7,8),true,(21443/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[270, 1, 3, 327, 323, 13, 16],⟨areaIndex (4,6,7),true,(143841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[270, 210, 323, 324, 328, 187, 42],⟨areaIndex (3,6,7),true,(121073/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,6,7),true,(121073/1000000)⟩, ⟨areaIndex (4,6,7),true,(143841/1000000)⟩, ⟨areaIndex (0,7,8),true,(21443/125000)⟩,
   ⟨areaIndex (3,7,9),true,(1303/10000)⟩, ⟨areaIndex (4,7,9),true,(65829/500000)⟩, ⟨areaIndex (1,7,9),true,(16247/100000)⟩,
   ⟨areaIndex (1,2,7),true,(166529/1000000)⟩, ⟨areaIndex (2,6,7),true,(5389/40000)⟩, ⟨areaIndex (1,2,8),true,(32103/100000)⟩,
   ⟨areaIndex (4,7,8),true,(6149/40000)⟩, ⟨areaIndex (5,6,8),true,(136507/1000000)⟩, ⟨areaIndex (1,2,6),true,(95221/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[198, 13, 321, 324, 55, 5],⟨areaIndex (1,6,9),true,(16183/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[199, 14, 322, 325, 333, 45, 310],⟨areaIndex (2,6,9),true,(128629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,4, true⟩,[216, 2, 9, 39, 347, 253, 18],⟨areaIndex (0,4,7),true,(261651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[271, 300, 38, 48, 320, 306, 45],⟨areaIndex (3,8,9),true,(10333/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[217, 5, 11, 319, 321, 307, 45],⟨areaIndex (3,7,9),true,(130437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,6, false⟩,[272, 14, 315, 320, 349, 21, 61],⟨areaIndex (0,6,7),true,(123589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[273, 15, 316, 321, 322, 41],⟨areaIndex (2,5,7),true,(29303/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[269, 17, 21, 304, 195, 50, 7],⟨areaIndex (3,7,8),true,(82577/500000)⟩⟩,
   .regular ⟨.polynomial 47,[329, 20],⟨areaIndex (1,5,9),true,(176929/250000)⟩⟩, .regular ⟨.polynomial 66,[358, 353, 20],⟨areaIndex (0,1,2),true,(281221/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[359, 26, 335],⟨areaIndex (0,1,4),true,(106421/250000)⟩⟩, .regular ⟨.polynomial 49,[360, 5, 332],⟨areaIndex (0,1,7),true,(309589/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(309589/1000000)⟩, ⟨areaIndex (0,1,4),true,(106421/250000)⟩, ⟨areaIndex (0,1,2),true,(281221/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(176929/250000)⟩, ⟨areaIndex (3,7,8),true,(82577/500000)⟩, ⟨areaIndex (2,5,7),true,(29303/200000)⟩,
   ⟨areaIndex (0,6,7),true,(123589/1000000)⟩, ⟨areaIndex (3,7,9),true,(130437/1000000)⟩, ⟨areaIndex (3,8,9),true,(10333/50000)⟩,
   ⟨areaIndex (0,4,7),true,(261651/1000000)⟩, ⟨areaIndex (2,6,9),true,(128629/1000000)⟩, ⟨areaIndex (1,6,9),true,(16183/125000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 50,[361, 44, 11],⟨areaIndex (0,1,9),true,(183459/500000)⟩⟩, .regular ⟨.polynomial 51,[10, 348, 17],⟨areaIndex (0,4,9),true,(486309/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[16, 349, 304],⟨areaIndex (0,8,9),true,(44693/125000)⟩⟩, .regular ⟨.polynomial 67,[21, 44, 330],⟨areaIndex (1,2,4),true,(201789/500000)⟩⟩,
   .regular ⟨.polynomial 53,[340, 337, 29],⟨areaIndex (1,5,7),true,(201537/500000)⟩⟩, .regular ⟨.polynomial 54,[332, 24, 18],⟨areaIndex (2,4,6),true,(185783/500000)⟩⟩,
   .regular ⟨.polynomial 55,[333, 328, 27],⟨areaIndex (2,4,8),true,(13589/40000)⟩⟩, .regular ⟨.polynomial 56,[12, 328, 312],⟨areaIndex (2,5,9),true,(66503/200000)⟩⟩,
   .regular ⟨.polynomial 57,[321, 12, 314],⟨areaIndex (3,5,7),true,(175577/500000)⟩⟩, .regular ⟨.polynomial 58,[322, 17, 313],⟨areaIndex (3,5,9),true,(19633/50000)⟩⟩,
   .regular ⟨.polynomial 70,[22, 17, 34],⟨areaIndex (3,6,9),true,(22461/62500)⟩⟩, .regular ⟨.polynomial 72,[320, 40, 315],⟨areaIndex (4,5,9),true,(385467/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(385467/1000000)⟩, ⟨areaIndex (3,6,9),true,(22461/62500)⟩, ⟨areaIndex (3,5,9),true,(19633/50000)⟩,
   ⟨areaIndex (3,5,7),true,(175577/500000)⟩, ⟨areaIndex (2,5,9),true,(66503/200000)⟩, ⟨areaIndex (2,4,8),true,(13589/40000)⟩,
   ⟨areaIndex (2,4,6),true,(185783/500000)⟩, ⟨areaIndex (1,5,7),true,(201537/500000)⟩, ⟨areaIndex (1,2,4),true,(201789/500000)⟩,
   ⟨areaIndex (0,8,9),true,(44693/125000)⟩, ⟨areaIndex (0,4,9),true,(486309/1000000)⟩, ⟨areaIndex (0,1,9),true,(183459/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 59,[14, 345, 373, 30, 224],⟨areaIndex (1,2,6),true,(47639/500000)⟩⟩, .regular ⟨.polynomial 60,[349, 30, 16, 346, 223],⟨areaIndex (1,6,9),true,(2023/15625)⟩⟩,
   .regular ⟨.polynomial 68,[346, 19, 345, 341, 294],⟨areaIndex (2,3,7),true,(93131/1000000)⟩⟩, .regular ⟨.polynomial 69,[16, 8, 367, 11, 310],⟨areaIndex (1,4,8),true,(206821/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[36, 320, 351, 336, 297],⟨areaIndex (2,5,8),true,(34457/250000)⟩⟩, .regular ⟨.polynomial 13,[16, 322, 364, 20, 307],⟨areaIndex (1,7,9),true,(2031/12500)⟩⟩,
   .regular ⟨.polynomial 14,[16, 323, 365, 6, 308],⟨areaIndex (4,7,9),true,(4119/31250)⟩⟩, .regular ⟨.polynomial 20,[11, 380, 22, 375, 363, 369, 306],⟨areaIndex (0,6,9),true,(144467/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[40, 367, 340, 20, 364, 34, 301],⟨areaIndex (0,2,7),true,(18453/100000)⟩⟩, .regular ⟨.polynomial 22,[326, 385, 368, 363, 55, 362, 305],⟨areaIndex (0,5,7),true,(547/2500)⟩⟩,
   .regular ⟨.polynomial 62,[354, 22, 285, 40, 379, 363, 318],⟨areaIndex (1,4,7),true,(72043/500000)⟩⟩, .regular ⟨.polynomial 27,[385, 33, 26, 379, 57, 10, 320],⟨areaIndex (2,5,6),true,(101551/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,6),true,(101551/500000)⟩, ⟨areaIndex (1,4,7),true,(72043/500000)⟩, ⟨areaIndex (0,5,7),true,(547/2500)⟩,
   ⟨areaIndex (0,2,7),true,(18453/100000)⟩, ⟨areaIndex (0,6,9),true,(144467/1000000)⟩, ⟨areaIndex (4,7,9),true,(4119/31250)⟩,
   ⟨areaIndex (1,7,9),true,(2031/12500)⟩, ⟨areaIndex (2,5,8),true,(34457/250000)⟩, ⟨areaIndex (1,4,8),true,(206821/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(93131/1000000)⟩, ⟨areaIndex (1,6,9),true,(2023/15625)⟩, ⟨areaIndex (1,2,6),true,(47639/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 63,[388, 329, 365, 58, 24, 14, 306],⟨areaIndex (0,3,7),true,(216741/1000000)⟩⟩, .regular ⟨.polynomial 64,[386, 381, 12],⟨areaIndex (0,1,2),true,(140639/500000)⟩⟩,
   .regular ⟨.polynomial 31,[387, 6, 12],⟨areaIndex (0,1,9),true,(366939/1000000)⟩⟩, .regular ⟨.polynomial 65,[36, 374, 8],⟨areaIndex (0,4,9),true,(486459/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 375, 333],⟨areaIndex (0,5,9),true,(253/625)⟩⟩, .regular ⟨.polynomial 35,[47, 6, 356],⟨areaIndex (1,2,4),true,(80723/200000)⟩⟩,
   .regular ⟨.polynomial 36,[17, 366, 6],⟨areaIndex (1,2,5),true,(19569/50000)⟩⟩, .regular ⟨.polynomial 44,[44, 12, 55],⟨areaIndex (4,6,9),true,(76703/200000)⟩⟩,
   .support 71 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [25, 309] ⟨areaIndex (4,8,9),true,(200413/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,3,4, false⟩,[334, 20, 389, 394, 296, 376, 365],⟨areaIndex (3,4,6),true,(5363/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,4,8, false⟩,[335, 21, 390, 395, 386, 18, 27],⟨areaIndex (4,6,8),true,(8509/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[336, 22, 391, 396, 13, 30, 40],⟨areaIndex (5,6,7),true,(217287/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(217287/1000000)⟩, ⟨areaIndex (4,6,8),true,(8509/50000)⟩, ⟨areaIndex (3,4,6),true,(5363/40000)⟩,
   ⟨areaIndex (4,8,9),true,(200413/1000000)⟩, ⟨areaIndex (4,6,9),true,(76703/200000)⟩, ⟨areaIndex (1,2,5),true,(19569/50000)⟩,
   ⟨areaIndex (1,2,4),true,(80723/200000)⟩, ⟨areaIndex (0,5,9),true,(253/625)⟩, ⟨areaIndex (0,4,9),true,(486459/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(366939/1000000)⟩, ⟨areaIndex (0,1,2),true,(140639/500000)⟩, ⟨areaIndex (0,3,7),true,(216741/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[337, 23, 392, 397, 383, 18, 357],⟨areaIndex (6,7,9),true,(107873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[249, 370, 43, 398, 11, 55],⟨areaIndex (1,2,6),true,(9529/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,5,8, true⟩,[250, 371, 44, 399, 386, 373, 344],⟨areaIndex (5,6,8),true,(13651/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[335, 24, 14, 18, 391, 32, 355],⟨areaIndex (4,7,8),true,(154477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[332, 349, 388, 392, 14, 10, 9],⟨areaIndex (1,2,8),true,(160591/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,6, true⟩,[332, 22, 388, 50, 397, 35, 51],⟨areaIndex (2,6,7),true,(134849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[332, 347, 389, 20, 16, 11, 386],⟨areaIndex (1,2,7),true,(8329/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[333, 348, 390, 21, 16, 46],⟨areaIndex (1,7,9),true,(162483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[334, 349, 391, 22, 16, 32],⟨areaIndex (4,7,9),true,(131831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[329, 52, 1, 386, 404, 294, 42],⟨areaIndex (0,7,8),true,(85787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[330, 53, 2, 387, 383, 12, 14],⟨areaIndex (4,6,7),true,(143919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[330, 270, 383, 384, 388, 247, 38],⟨areaIndex (3,6,7),true,(12123/100000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,6,7),true,(12123/100000)⟩, ⟨areaIndex (4,6,7),true,(143919/1000000)⟩, ⟨areaIndex (0,7,8),true,(85787/500000)⟩,
   ⟨areaIndex (4,7,9),true,(131831/1000000)⟩, ⟨areaIndex (1,7,9),true,(162483/1000000)⟩, ⟨areaIndex (1,2,7),true,(8329/50000)⟩,
   ⟨areaIndex (2,6,7),true,(134849/1000000)⟩, ⟨areaIndex (1,2,8),true,(160591/500000)⟩, ⟨areaIndex (4,7,8),true,(154477/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(13651/100000)⟩, ⟨areaIndex (1,2,6),true,(9529/100000)⟩, ⟨areaIndex (6,7,9),true,(107873/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[258, 12, 381, 384, 51, 4],⟨areaIndex (1,6,9),true,(64737/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[259, 13, 382, 385, 393, 41, 370],⟨areaIndex (2,6,9),true,(32159/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,4, true⟩,[276, 2, 8, 35, 407, 313, 78],⟨areaIndex (0,4,7),true,(261787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[331, 360, 34, 44, 380, 366, 41],⟨areaIndex (3,8,9),true,(208591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[277, 5, 10, 379, 381, 367, 41],⟨areaIndex (3,7,9),true,(26109/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[332, 13, 375, 380, 381, 36],⟨areaIndex (2,5,7),true,(146529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[328, 15, 19, 363, 254, 45, 6],⟨areaIndex (3,7,8),true,(6629/40000)⟩⟩, .regular ⟨.polynomial 47,[388, 18],⟨areaIndex (1,5,9),true,(707723/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[417, 412, 18],⟨areaIndex (0,1,2),true,(28129/100000)⟩⟩, .regular ⟨.polynomial 50,[418, 37, 8],⟨areaIndex (0,1,9),true,(366941/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[7, 405, 13],⟨areaIndex (0,4,9),true,(243309/500000)⟩⟩, .regular ⟨.polynomial 52,[13, 406, 361],⟨areaIndex (0,8,9),true,(178787/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(178787/500000)⟩, ⟨areaIndex (0,4,9),true,(243309/500000)⟩, ⟨areaIndex (0,1,9),true,(366941/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(28129/100000)⟩, ⟨areaIndex (1,5,9),true,(707723/1000000)⟩, ⟨areaIndex (3,7,8),true,(6629/40000)⟩,
   ⟨areaIndex (2,5,7),true,(146529/1000000)⟩, ⟨areaIndex (3,7,9),true,(26109/200000)⟩, ⟨areaIndex (3,8,9),true,(208591/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(261787/1000000)⟩, ⟨areaIndex (2,6,9),true,(32159/250000)⟩, ⟨areaIndex (1,6,9),true,(64737/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 67,[17, 37, 387],⟨areaIndex (1,2,4),true,(201833/500000)⟩⟩, .regular ⟨.polynomial 53,[397, 394, 25],⟨areaIndex (1,5,7),true,(403287/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[389, 20, 15],⟨areaIndex (2,4,6),true,(46471/125000)⟩⟩, .regular ⟨.polynomial 55,[390, 385, 23],⟨areaIndex (2,4,8),true,(340477/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[10, 385, 369],⟨areaIndex (2,5,9),true,(332529/1000000)⟩⟩, .regular ⟨.polynomial 57,[378, 10, 371],⟨areaIndex (3,5,7),true,(14069/40000)⟩⟩,
   .regular ⟨.polynomial 58,[379, 14, 370],⟨areaIndex (3,5,9),true,(394591/1000000)⟩⟩, .regular ⟨.polynomial 70,[19, 14, 30],⟨areaIndex (3,6,9),true,(11239/31250)⟩⟩,
   .regular ⟨.polynomial 72,[377, 35, 372],⟨areaIndex (4,5,9),true,(386413/1000000)⟩⟩, .regular ⟨.polynomial 59,[12, 402, 430, 26, 281],⟨areaIndex (1,2,6),true,(95303/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[406, 26, 14, 403, 280],⟨areaIndex (1,6,9),true,(5179/40000)⟩⟩, .regular ⟨.polynomial 68,[403, 17, 402, 398, 351],⟨areaIndex (2,3,7),true,(23283/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(23283/250000)⟩, ⟨areaIndex (1,6,9),true,(5179/40000)⟩, ⟨areaIndex (1,2,6),true,(95303/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(386413/1000000)⟩, ⟨areaIndex (3,6,9),true,(11239/31250)⟩, ⟨areaIndex (3,5,9),true,(394591/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(14069/40000)⟩, ⟨areaIndex (2,5,9),true,(332529/1000000)⟩, ⟨areaIndex (2,4,8),true,(340477/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(46471/125000)⟩, ⟨areaIndex (1,5,7),true,(403287/1000000)⟩, ⟨areaIndex (1,2,4),true,(201833/500000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 69,[73, 8, 424, 11, 367],⟨areaIndex (1,4,8),true,(103597/500000)⟩⟩, .regular ⟨.polynomial 12,[32, 377, 408, 393, 354],⟨areaIndex (2,5,8),true,(17231/125000)⟩⟩,
   .regular ⟨.polynomial 13,[16, 379, 421, 18, 364],⟨areaIndex (1,7,9),true,(40621/250000)⟩⟩, .regular ⟨.polynomial 14,[16, 380, 422, 6, 365],⟨areaIndex (4,7,9),true,(65999/500000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 437, 20, 432, 420, 426, 363],⟨areaIndex (0,6,9),true,(144469/1000000)⟩⟩, .regular ⟨.polynomial 61,[36, 424, 397, 77, 421, 31, 358],⟨areaIndex (0,2,7),true,(92277/500000)⟩⟩,
   .regular ⟨.polynomial 22,[383, 442, 425, 420, 49, 419, 362],⟨areaIndex (0,5,7),true,(43761/200000)⟩⟩, .regular ⟨.polynomial 62,[411, 79, 342, 36, 436, 420, 375],⟨areaIndex (1,4,7),true,(28819/200000)⟩⟩,
   .regular ⟨.polynomial 27,[442, 30, 24, 436, 51, 10, 377],⟨areaIndex (2,5,6),true,(25391/125000)⟩⟩, .regular ⟨.polynomial 63,[445, 386, 422, 52, 81, 14, 363],⟨areaIndex (0,3,7),true,(108699/500000)⟩⟩,
   .regular ⟨.polynomial 64,[443, 438, 12],⟨areaIndex (0,1,2),true,(281303/1000000)⟩⟩, .regular ⟨.polynomial 31,[444, 6, 12],⟨areaIndex (0,1,9),true,(11467/31250)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(11467/31250)⟩, ⟨areaIndex (0,1,2),true,(281303/1000000)⟩, ⟨areaIndex (0,3,7),true,(108699/500000)⟩,
   ⟨areaIndex (2,5,6),true,(25391/125000)⟩, ⟨areaIndex (1,4,7),true,(28819/200000)⟩, ⟨areaIndex (0,5,7),true,(43761/200000)⟩,
   ⟨areaIndex (0,2,7),true,(92277/500000)⟩, ⟨areaIndex (0,6,9),true,(144469/1000000)⟩, ⟨areaIndex (4,7,9),true,(65999/500000)⟩,
   ⟨areaIndex (1,7,9),true,(40621/250000)⟩, ⟨areaIndex (2,5,8),true,(17231/125000)⟩, ⟨areaIndex (1,4,8),true,(103597/500000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 65,[33, 431, 8],⟨areaIndex (0,4,9),true,(97357/200000)⟩⟩, .regular ⟨.polynomial 33,[6, 432, 390],⟨areaIndex (0,5,9),true,(80961/200000)⟩⟩,
   .regular ⟨.polynomial 35,[43, 6, 413],⟨areaIndex (1,2,4),true,(16147/40000)⟩⟩, .regular ⟨.polynomial 36,[17, 423, 6],⟨areaIndex (1,2,5),true,(391431/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[41, 12, 51],⟨areaIndex (4,6,9),true,(38379/100000)⟩⟩, .support 71 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [25, 366] ⟨areaIndex (4,8,9),true,(25107/125000)⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,3,4, false⟩,[391, 20, 446, 451, 353, 433, 422],⟨areaIndex (3,4,6),true,(33519/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,4,8, false⟩,[392, 21, 447, 452, 443, 18, 27],⟨areaIndex (4,6,8),true,(170421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[393, 22, 448, 453, 13, 30, 38],⟨areaIndex (5,6,7),true,(108673/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[394, 23, 449, 454, 440, 18, 414],⟨areaIndex (6,7,9),true,(53937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[306, 427, 100, 455, 11, 51],⟨areaIndex (1,2,6),true,(47653/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[391, 23, 13, 17, 447, 31, 411],⟨areaIndex (4,7,8),true,(154851/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(154851/1000000)⟩, ⟨areaIndex (1,2,6),true,(47653/500000)⟩, ⟨areaIndex (6,7,9),true,(53937/500000)⟩,
   ⟨areaIndex (5,6,7),true,(108673/500000)⟩, ⟨areaIndex (4,6,8),true,(170421/1000000)⟩, ⟨areaIndex (3,4,6),true,(33519/250000)⟩,
   ⟨areaIndex (4,8,9),true,(25107/125000)⟩, ⟨areaIndex (4,6,9),true,(38379/100000)⟩, ⟨areaIndex (1,2,5),true,(391431/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(16147/40000)⟩, ⟨areaIndex (0,5,9),true,(80961/200000)⟩, ⟨areaIndex (0,4,9),true,(97357/200000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[388, 405, 444, 448, 13, 9, 8],⟨areaIndex (1,2,8),true,(321217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,6, true⟩,[388, 21, 444, 46, 453, 34, 47],⟨areaIndex (2,6,7),true,(134879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[388, 403, 445, 19, 15, 10, 442],⟨areaIndex (1,2,7),true,(2603/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[389, 404, 446, 20, 15, 43],⟨areaIndex (1,7,9),true,(32497/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[390, 405, 447, 21, 15, 31],⟨areaIndex (4,7,9),true,(132023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[385, 48, 1, 442, 460, 350, 41],⟨areaIndex (0,7,8),true,(42897/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[386, 49, 2, 443, 439, 11, 13],⟨areaIndex (4,6,7),true,(71979/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[386, 326, 439, 440, 444, 303, 37],⟨areaIndex (3,6,7),true,(12129/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[314, 11, 437, 440, 448, 39, 425],⟨areaIndex (2,6,9),true,(64319/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,4, true⟩,[331, 1, 7, 33, 462, 368, 133],⟨areaIndex (0,4,7),true,(261839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[386, 415, 32, 42, 435, 421, 39],⟨areaIndex (3,8,9),true,(104797/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[332, 4, 9, 434, 436, 422, 39],⟨areaIndex (3,7,9),true,(130583/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(130583/1000000)⟩, ⟨areaIndex (3,8,9),true,(104797/500000)⟩, ⟨areaIndex (0,4,7),true,(261839/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(64319/500000)⟩, ⟨areaIndex (3,6,7),true,(12129/100000)⟩, ⟨areaIndex (4,6,7),true,(71979/500000)⟩,
   ⟨areaIndex (0,7,8),true,(42897/250000)⟩, ⟨areaIndex (4,7,9),true,(132023/1000000)⟩, ⟨areaIndex (1,7,9),true,(32497/200000)⟩,
   ⟨areaIndex (1,2,7),true,(2603/15625)⟩, ⟨areaIndex (2,6,7),true,(134879/1000000)⟩, ⟨areaIndex (1,2,8),true,(321217/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[387, 12, 430, 435, 436, 34],⟨areaIndex (2,5,7),true,(146533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[383, 70, 17, 418, 309, 43, 5],⟨areaIndex (3,7,8),true,(4149/25000)⟩⟩,
   .regular ⟨.polynomial 47,[443, 16],⟨areaIndex (1,5,9),true,(176931/250000)⟩⟩, .regular ⟨.polynomial 66,[472, 467, 16],⟨areaIndex (0,1,2),true,(140653/500000)⟩⟩,
   .regular ⟨.polynomial 51,[6, 459, 11],⟨areaIndex (0,4,9),true,(243431/500000)⟩⟩, .regular ⟨.polynomial 52,[11, 460, 415],⟨areaIndex (0,8,9),true,(89397/250000)⟩⟩,
   .regular ⟨.polynomial 67,[15, 34, 441],⟨areaIndex (1,2,4),true,(403687/1000000)⟩⟩, .regular ⟨.polynomial 53,[451, 448, 22],⟨areaIndex (1,5,7),true,(201673/500000)⟩⟩,
   .regular ⟨.polynomial 54,[443, 18, 13],⟨areaIndex (2,4,6),true,(371837/1000000)⟩⟩, .regular ⟨.polynomial 55,[444, 439, 21],⟨areaIndex (2,4,8),true,(340851/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[9, 439, 423],⟨areaIndex (2,5,9),true,(332533/1000000)⟩⟩, .regular ⟨.polynomial 57,[432, 9, 425],⟨areaIndex (3,5,7),true,(8799/25000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(8799/25000)⟩, ⟨areaIndex (2,5,9),true,(332533/1000000)⟩, ⟨areaIndex (2,4,8),true,(340851/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(371837/1000000)⟩, ⟨areaIndex (1,5,7),true,(201673/500000)⟩, ⟨areaIndex (1,2,4),true,(403687/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(89397/250000)⟩, ⟨areaIndex (0,4,9),true,(243431/500000)⟩, ⟨areaIndex (0,1,2),true,(140653/500000)⟩,
   ⟨areaIndex (1,5,9),true,(176931/250000)⟩, ⟨areaIndex (3,7,8),true,(4149/25000)⟩, ⟨areaIndex (2,5,7),true,(146533/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 58,[433, 13, 424],⟨areaIndex (3,5,9),true,(197797/500000)⟩⟩, .regular ⟨.polynomial 70,[17, 13, 27],⟨areaIndex (3,6,9),true,(359747/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[431, 32, 426],⟨areaIndex (4,5,9),true,(48357/125000)⟩⟩, .regular ⟨.polynomial 59,[11, 456, 484, 24, 335],⟨areaIndex (1,2,6),true,(95309/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[456, 15, 455, 451, 404],⟨areaIndex (2,3,7),true,(93133/1000000)⟩⟩, .regular ⟨.polynomial 69,[126, 7, 477, 10, 420],⟨areaIndex (1,4,8),true,(207377/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[29, 430, 461, 446, 407],⟨areaIndex (2,5,8),true,(34463/250000)⟩⟩, .regular ⟨.polynomial 14,[14, 432, 474, 4, 417],⟨areaIndex (4,7,9),true,(66051/500000)⟩⟩,
   .regular ⟨.polynomial 61,[31, 475, 448, 128, 472, 26, 409],⟨areaIndex (0,2,7),true,(2307/12500)⟩⟩, .regular ⟨.polynomial 22,[434, 493, 476, 471, 43, 470, 413],⟨areaIndex (0,5,7),true,(109403/500000)⟩⟩,
   .regular ⟨.polynomial 62,[462, 130, 393, 31, 487, 471, 426],⟨areaIndex (1,4,7),true,(144097/1000000)⟩⟩, .regular ⟨.polynomial 27,[493, 26, 20, 487, 45, 7, 428],⟨areaIndex (2,5,6),true,(101567/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,6),true,(101567/500000)⟩, ⟨areaIndex (1,4,7),true,(144097/1000000)⟩, ⟨areaIndex (0,5,7),true,(109403/500000)⟩,
   ⟨areaIndex (0,2,7),true,(2307/12500)⟩, ⟨areaIndex (4,7,9),true,(66051/500000)⟩, ⟨areaIndex (2,5,8),true,(34463/250000)⟩,
   ⟨areaIndex (1,4,8),true,(207377/1000000)⟩, ⟨areaIndex (2,3,7),true,(93133/1000000)⟩, ⟨areaIndex (1,2,6),true,(95309/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(48357/125000)⟩, ⟨areaIndex (3,6,9),true,(359747/1000000)⟩, ⟨areaIndex (3,5,9),true,(197797/500000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 63,[496, 437, 473, 46, 132, 11, 414],⟨areaIndex (0,3,7),true,(217737/1000000)⟩⟩, .regular ⟨.polynomial 64,[494, 489, 9],⟨areaIndex (0,1,2),true,(281309/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[28, 481, 6],⟨areaIndex (0,4,9),true,(486941/1000000)⟩⟩, .regular ⟨.polynomial 33,[5, 482, 440],⟨areaIndex (0,5,9),true,(202403/500000)⟩⟩,
   .regular ⟨.polynomial 35,[37, 5, 463],⟨areaIndex (1,2,4),true,(403689/1000000)⟩⟩, .regular ⟨.polynomial 36,[13, 473, 5],⟨areaIndex (1,2,5),true,(391443/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[35, 10, 44],⟨areaIndex (4,6,9),true,(191967/500000)⟩⟩, .support 71 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [21, 416] ⟨areaIndex (4,8,9),true,(201077/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,4,8, false⟩,[441, 16, 496, 501, 492, 14, 22],⟨areaIndex (4,6,8),true,(8527/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[442, 17, 497, 502, 11, 25, 32],⟨areaIndex (5,6,7),true,(108681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[354, 475, 148, 503, 8, 43],⟨areaIndex (1,2,6),true,(9531/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[439, 18, 10, 14, 495, 25, 459],⟨areaIndex (4,7,8),true,(155041/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(155041/1000000)⟩, ⟨areaIndex (1,2,6),true,(9531/100000)⟩, ⟨areaIndex (5,6,7),true,(108681/500000)⟩,
   ⟨areaIndex (4,6,8),true,(8527/50000)⟩, ⟨areaIndex (4,8,9),true,(201077/1000000)⟩, ⟨areaIndex (4,6,9),true,(191967/500000)⟩,
   ⟨areaIndex (1,2,5),true,(391443/1000000)⟩, ⟨areaIndex (1,2,4),true,(403689/1000000)⟩, ⟨areaIndex (0,5,9),true,(202403/500000)⟩,
   ⟨areaIndex (0,4,9),true,(486941/1000000)⟩, ⟨areaIndex (0,1,2),true,(281309/1000000)⟩, ⟨areaIndex (0,3,7),true,(217737/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[436, 453, 492, 496, 10, 7, 6],⟨areaIndex (1,2,8),true,(160613/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,6, true⟩,[436, 17, 492, 39, 501, 28, 40],⟨areaIndex (2,6,7),true,(134889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[436, 451, 493, 16, 12, 8, 490],⟨areaIndex (1,2,7),true,(83297/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[437, 452, 494, 17, 12, 24],⟨areaIndex (4,7,9),true,(66057/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[432, 40, 48, 489, 507, 397, 34],⟨areaIndex (0,7,8),true,(171593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[433, 41, 49, 490, 486, 58, 10],⟨areaIndex (4,6,7),true,(143979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[433, 373, 486, 487, 491, 350, 30],⟨areaIndex (3,6,7),true,(24263/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[361, 9, 484, 487, 495, 32, 472],⟨areaIndex (2,6,9),true,(128639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,4, true⟩,[378, 1, 6, 27, 509, 415, 180],⟨areaIndex (0,4,7),true,(261861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[433, 462, 26, 35, 482, 468, 32],⟨areaIndex (3,8,9),true,(21011/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[379, 4, 8, 481, 483, 469, 32],⟨areaIndex (3,7,9),true,(130597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[429, 116, 14, 464, 355, 35, 4],⟨areaIndex (3,7,8),true,(10379/62500)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(10379/62500)⟩, ⟨areaIndex (3,7,9),true,(130597/1000000)⟩, ⟨areaIndex (3,8,9),true,(21011/100000)⟩,
   ⟨areaIndex (0,4,7),true,(261861/1000000)⟩, ⟨areaIndex (2,6,9),true,(128639/1000000)⟩, ⟨areaIndex (3,6,7),true,(24263/200000)⟩,
   ⟨areaIndex (4,6,7),true,(143979/1000000)⟩, ⟨areaIndex (0,7,8),true,(171593/1000000)⟩, ⟨areaIndex (4,7,9),true,(66057/500000)⟩,
   ⟨areaIndex (1,2,7),true,(83297/500000)⟩, ⟨areaIndex (2,6,7),true,(134889/1000000)⟩, ⟨areaIndex (1,2,8),true,(160613/500000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 66,[517, 512, 13],⟨areaIndex (0,1,2),true,(28131/100000)⟩⟩, .regular ⟨.polynomial 51,[4, 504, 9],⟨areaIndex (0,4,9),true,(19479/40000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 505, 460],⟨areaIndex (0,8,9),true,(357593/1000000)⟩⟩, .regular ⟨.polynomial 67,[12, 28, 486],⟨areaIndex (1,2,4),true,(403691/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[487, 14, 10],⟨areaIndex (2,4,6),true,(92967/250000)⟩⟩, .regular ⟨.polynomial 55,[488, 483, 17],⟨areaIndex (2,4,8),true,(341041/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[475, 6, 468],⟨areaIndex (3,5,7),true,(5501/15625)⟩⟩, .regular ⟨.polynomial 58,[476, 9, 467],⟨areaIndex (3,5,9),true,(39611/100000)⟩⟩,
   .regular ⟨.polynomial 70,[13, 9, 70],⟨areaIndex (3,6,9),true,(179893/500000)⟩⟩, .regular ⟨.polynomial 72,[474, 25, 469],⟨areaIndex (4,5,9),true,(387077/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[9, 499, 527, 19, 378],⟨areaIndex (1,2,6),true,(95311/1000000)⟩⟩, .regular ⟨.polynomial 69,[168, 5, 519, 7, 462],⟨areaIndex (1,4,8),true,(207469/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(207469/1000000)⟩, ⟨areaIndex (1,2,6),true,(95311/1000000)⟩, ⟨areaIndex (4,5,9),true,(387077/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(179893/500000)⟩, ⟨areaIndex (3,5,9),true,(39611/100000)⟩, ⟨areaIndex (3,5,7),true,(5501/15625)⟩,
   ⟨areaIndex (2,4,8),true,(341041/1000000)⟩, ⟨areaIndex (2,4,6),true,(92967/250000)⟩, ⟨areaIndex (1,2,4),true,(403691/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(357593/1000000)⟩, ⟨areaIndex (0,4,9),true,(19479/40000)⟩, ⟨areaIndex (0,1,2),true,(28131/100000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 12,[23, 472, 503, 488, 449],⟨areaIndex (2,5,8),true,(68927/500000)⟩⟩, .regular ⟨.polynomial 14,[11, 474, 516, 3, 459],⟨areaIndex (4,7,9),true,(132153/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[25, 517, 490, 170, 514, 21, 451],⟨areaIndex (0,2,7),true,(92281/500000)⟩⟩, .regular ⟨.polynomial 27,[533, 19, 60, 527, 35, 4, 468],⟨areaIndex (2,5,6),true,(3174/15625)⟩⟩,
   .regular ⟨.polynomial 63,[536, 477, 513, 36, 172, 8, 454],⟨areaIndex (0,3,7),true,(217911/1000000)⟩⟩, .regular ⟨.polynomial 64,[534, 529, 6],⟨areaIndex (0,1,2),true,(281311/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[21, 521, 4],⟨areaIndex (0,4,9),true,(243507/500000)⟩⟩, .regular ⟨.polynomial 36,[8, 511, 3],⟨areaIndex (1,2,5),true,(391447/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[26, 6, 82],⟨areaIndex (4,6,9),true,(192003/500000)⟩⟩, .support 71 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [15, 454] ⟨areaIndex (4,8,9),true,(201189/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,4,8, false⟩,[479, 11, 534, 539, 530, 10, 16],⟨areaIndex (4,6,8),true,(853/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[475, 54, 6, 8, 531, 17, 495],⟨areaIndex (4,7,8),true,(77569/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(77569/500000)⟩, ⟨areaIndex (4,6,8),true,(853/5000)⟩, ⟨areaIndex (4,8,9),true,(201189/1000000)⟩,
   ⟨areaIndex (4,6,9),true,(192003/500000)⟩, ⟨areaIndex (1,2,5),true,(391447/1000000)⟩, ⟨areaIndex (0,4,9),true,(243507/500000)⟩,
   ⟨areaIndex (0,1,2),true,(281311/1000000)⟩, ⟨areaIndex (0,3,7),true,(217911/1000000)⟩, ⟨areaIndex (2,5,6),true,(3174/15625)⟩,
   ⟨areaIndex (0,2,7),true,(92281/500000)⟩, ⟨areaIndex (4,7,9),true,(132153/1000000)⟩, ⟨areaIndex (2,5,8),true,(68927/500000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[472, 489, 528, 532, 6, 20, 4],⟨areaIndex (1,2,8),true,(80307/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,6, true⟩,[472, 11, 528, 28, 537, 20, 29],⟨areaIndex (2,6,7),true,(67447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[472, 487, 529, 52, 7, 16],⟨areaIndex (4,7,9),true,(66079/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[467, 28, 83, 524, 542, 432, 24],⟨areaIndex (0,7,8),true,(34319/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[468, 29, 84, 525, 521, 93, 7],⟨areaIndex (4,6,7),true,(143989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[468, 408, 521, 522, 526, 385, 22],⟨areaIndex (3,6,7),true,(60663/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,4, true⟩,[412, 0, 4, 61, 543, 449, 214],⟨areaIndex (0,4,7),true,(26187/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[467, 496, 18, 25, 516, 502, 23],⟨areaIndex (3,8,9),true,(1683/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[413, 3, 6, 515, 517, 503, 23],⟨areaIndex (3,7,9),true,(130603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[463, 150, 10, 498, 389, 26, 3],⟨areaIndex (3,7,8),true,(5191/31250)⟩⟩,
   .regular ⟨.polynomial 51,[3, 537, 7],⟨areaIndex (0,4,9),true,(121757/250000)⟩⟩, .regular ⟨.polynomial 54,[518, 9, 6],⟨areaIndex (2,4,6),true,(371883/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(371883/1000000)⟩, ⟨areaIndex (0,4,9),true,(121757/250000)⟩, ⟨areaIndex (3,7,8),true,(5191/31250)⟩,
   ⟨areaIndex (3,7,9),true,(130603/1000000)⟩, ⟨areaIndex (3,8,9),true,(1683/8000)⟩, ⟨areaIndex (0,4,7),true,(26187/100000)⟩,
   ⟨areaIndex (3,6,7),true,(60663/500000)⟩, ⟨areaIndex (4,6,7),true,(143989/1000000)⟩, ⟨areaIndex (0,7,8),true,(34319/200000)⟩,
   ⟨areaIndex (4,7,9),true,(66079/500000)⟩, ⟨areaIndex (2,6,7),true,(67447/500000)⟩, ⟨areaIndex (1,2,8),true,(80307/250000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 55,[519, 514, 12],⟨areaIndex (2,4,8),true,(170569/500000)⟩⟩, .regular ⟨.polynomial 57,[506, 3, 499],⟨areaIndex (3,5,7),true,(22007/62500)⟩⟩,
   .regular ⟨.polynomial 58,[507, 6, 498],⟨areaIndex (3,5,9),true,(3171/8000)⟩⟩, .regular ⟨.polynomial 70,[9, 6, 101],⟨areaIndex (3,6,9),true,(359803/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[505, 18, 500],⟨areaIndex (4,5,9),true,(387189/1000000)⟩⟩, .regular ⟨.polynomial 14,[6, 502, 544, 0, 487],⟨areaIndex (4,7,9),true,(66089/500000)⟩⟩,
   .regular ⟨.polynomial 61,[17, 545, 518, 198, 542, 14, 479],⟨areaIndex (0,2,7),true,(184563/1000000)⟩⟩, .regular ⟨.polynomial 63,[563, 504, 540, 63, 199, 4, 481],⟨areaIndex (0,3,7),true,(218001/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 2, 106],⟨areaIndex (4,6,9),true,(384041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[497, 76, 1, 2, 553, 8, 517],⟨areaIndex (4,7,8),true,(38797/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,6, true⟩,[493, 4, 549, 15, 558, 10, 50],⟨areaIndex (2,6,7),true,(8431/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[487, 14, 103, 544, 540, 112, 2],⟨areaIndex (4,6,7),true,(71997/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(71997/500000)⟩, ⟨areaIndex (2,6,7),true,(8431/62500)⟩, ⟨areaIndex (4,7,8),true,(38797/250000)⟩,
   ⟨areaIndex (4,6,9),true,(384041/1000000)⟩, ⟨areaIndex (0,3,7),true,(218001/1000000)⟩, ⟨areaIndex (0,2,7),true,(184563/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(66089/500000)⟩, ⟨areaIndex (4,5,9),true,(387189/1000000)⟩, ⟨areaIndex (3,6,9),true,(359803/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(3171/8000)⟩, ⟨areaIndex (3,5,7),true,(22007/62500)⟩, ⟨areaIndex (2,4,8),true,(170569/500000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[487, 427, 540, 541, 545, 404, 10],⟨areaIndex (3,6,7),true,(121331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[430, 1, 2, 532, 534, 520, 9],⟨areaIndex (3,7,9),true,(26121/200000)⟩⟩,
   .regular ⟨.polynomial 55,[533, 528, 4],⟨areaIndex (2,4,8),true,(85297/250000)⟩⟩, .regular ⟨.polynomial 70,[2, 1, 113],⟨areaIndex (3,6,9),true,(35981/100000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(35981/100000)⟩, ⟨areaIndex (2,4,8),true,(85297/250000)⟩, ⟨areaIndex (3,7,9),true,(26121/200000)⟩,
   ⟨areaIndex (3,6,7),true,(121331/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(281311/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(202403/500000)⟩,
   ⟨areaIndex (1,2,6),true,(95311/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(85297/250000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(35981/100000)⟩,
   ⟨areaIndex (6,7,9),true,(53937/500000)⟩]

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
  have hsub : exported.all (state40.contains) = true := by decide +kernel
  intro e he
  exact hb41 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhhmpStage1
