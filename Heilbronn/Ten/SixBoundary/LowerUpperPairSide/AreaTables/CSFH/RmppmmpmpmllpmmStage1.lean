module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmmpmpmLLpmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmllpmmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((76907/500000),(53033/125000)), ((13737/125000),(6647/40000)), ((111753/200000),(859411/1000000)), ((14719/20000),(907/1000)), ((226861/500000),(1165687/2000000)), ((439793/500000),(1)), ((136697/500000),(285443/500000)), ((2563/12500),(495661/1000000)), ((119497/200000),(209243/250000)), ((221103/1000000),(8074/15625)), ((221243/1000000),(72607/200000)), ((397541/500000),(420219/500000)), ((237991/250000),(1)), ((24619/200000),(99197/250000))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,2,6) true, Bracket.fact (1,5,6) false, Bracket.fact (0,3,6) false,
   Bracket.fact (1,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (0,6,8) true, Bracket.fact (1,6,8) true, Bracket.fact (2,4,6) true,
   Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false,
   Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true,
   Bracket.fact (5,6,8) true, Bracket.fact (5,6,9) true, Bracket.fact (6,8,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (5,6,7) true, Bracket.fact (2,6,8) false,
   Bracket.fact (1,4,6) false, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(1122659724317/2000000000000)⟩, ⟨areaIndex (4,5,6),false,(11583431719/25000000000)⟩, ⟨areaIndex (3,4,5),false,(102065654483/500000000000)⟩,
   ⟨areaIndex (2,5,9),false,(33147312341/50000000000)⟩, ⟨areaIndex (2,5,8),false,(29744597129/100000000000)⟩, ⟨areaIndex (2,4,9),false,(120728700471/250000000000)⟩,
   ⟨areaIndex (2,4,5),false,(123229219789/200000000000)⟩, ⟨areaIndex (2,3,5),false,(189606971/200000000)⟩, ⟨areaIndex (2,3,4),false,(536509001/1000000000)⟩,
   ⟨areaIndex (1,8,9),false,(734370966587/1000000000000)⟩, ⟨areaIndex (1,5,9),false,(29178419189/31250000000)⟩, ⟨areaIndex (1,5,8),false,(21593735903/62500000000)⟩,
   ⟨areaIndex (1,4,9),false,(84778073853/100000000000)⟩, ⟨areaIndex (1,4,5),false,(1165687/2000000)⟩, ⟨areaIndex (1,3,8),false,(333065700451/500000000000)⟩,
   ⟨areaIndex (1,3,5),false,(123722459/125000000)⟩, ⟨areaIndex (1,3,4),false,(6370652553/10000000000)⟩, ⟨areaIndex (1,2,5),false,(149903/200000)⟩,
   ⟨areaIndex (0,8,9),false,(139555214433/200000000000)⟩, ⟨areaIndex (0,5,9),false,(423093/500000)⟩, ⟨areaIndex (0,4,9),false,(1728180738953/2000000000000)⟩,
   ⟨areaIndex (0,4,5),false,(493194009891/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(423093/500000)⟩, ⟨areaIndex (0,2,3),false,(52445789281/62500000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(16775497081/125000000000)⟩,
   ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (3,6,8),true,(178430051933/1000000000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(141483632853/1000000000000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(134494088391/1000000000000)⟩,
   ⟨areaIndex (3,4,6),true,(423000679107/2000000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,6,9),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(226861/500000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(189035910401/250000000000)⟩, ⟨areaIndex (2,3,4),true,(2753030813/8000000000)⟩,
   ⟨areaIndex (1,8,9),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(279/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(103080134009/250000000000)⟩,
   ⟨areaIndex (1,3,8),true,(59763574441/125000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(8557172877/10000000000)⟩, ⟨areaIndex (1,3,4),true,(911813341/2000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(39259/100000)⟩, ⟨areaIndex (1,2,3),true,(577853221/2000000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(50368402623/500000000000)⟩, ⟨areaIndex (0,5,7),true,(27204806517/100000000000)⟩, ⟨areaIndex (0,5,6),true,(31120575717/250000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(72524229957/250000000000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(227661/500000)⟩, ⟨areaIndex (0,3,4),true,(36797057523/125000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(64274879581/125000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(141320660871/1000000000000)⟩,
   ⟨areaIndex (0,1,8),true,(10450305893/100000000000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(40695313091/250000000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (1122659724317/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,6) true false
      [((-1),[4, 7]), ((-1),[5, 6]), ((1),[4, 5]), ((1),[6])] (11583431719/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (102065654483/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (33147312341/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (29744597129/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (120728700471/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (123229219789/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (189606971/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (536509001/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (734370966587/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (29178419189/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (21593735903/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (84778073853/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (1165687/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (333065700451/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (123722459/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (6370652553/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (149903/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (139555214433/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (423093/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (1728180738953/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (493194009891/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (423093/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (52445789281/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,8,9) true true
      [((-1),[10, 13]), ((1),[10]), ((1),[4, 13]), ((1),[11, 12]), ((-1),[4, 11]), ((-1),[12])] (16775497081/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,6,8) false true
      [((1),[6, 11]), ((-1),[3, 6]), ((-1),[11]), ((-1),[7, 10]), ((1),[7]), ((1),[3, 10])] (178430051933/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,9) true true
      [((-1),[4, 13]), ((1),[3, 4]), ((1),[13]), ((1),[12]), ((-1),[]), ((-1),[3, 12])] (141483632853/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (134494088391/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,6) true true
      [((-1),[4, 7]), ((1),[3, 4]), ((1),[7]), ((1),[6]), ((-1),[]), ((-1),[3, 6])] (423000679107/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (226861/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (189035910401/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (2753030813/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (103080134009/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (59763574441/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (8557172877/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (911813341/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (39259/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true true
      [((-1),[2, 3]), ((1),[1, 3])] (577853221/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (50368402623/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (27204806517/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,6) false true
      [((-1),[5, 6]), ((1),[0, 6])] (31120575717/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (72524229957/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (227661/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (36797057523/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (64274879581/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (141320660871/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (10450305893/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (40695313091/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,5) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (3,5,6) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (4,5,9) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,2,3,4,6⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,3,4,5,6⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,5,7,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨9,0,1,7,8⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨9,1,4,7,8⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 5 1 3 4 6

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 5 0 3 4 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 4 0 5 7 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 6 1 5 8 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 2 7 1 4 8 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 4 7 0 2 3 5

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 4 7 2 3 5 6

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 4 8 0 1 3 5

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 4 8 0 2 3 5

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 5 8 2 3 4 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 6 8 2 3 4 5

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,2,5,6)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,3,5,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,4,5,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,5,7,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,2,5,6)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,3,8,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,4,5,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,4,6,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,3,4,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,4,7,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,7,8,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (3,5,7,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (3,5,8,9)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (4,5,7,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (4,5,8,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def terms46 : SignedPoly := [((1),[(4,5,7),(4,5,6)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(4,6,7)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 6) (e := 5) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms47 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation48 : Relation := .fan (1,2,3) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (1,4,5) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (1,4,7) 6

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (4,5,6) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (4,5,7) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨4,1,5,7,8⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨5,0,4,7,8⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨5,4,6,7,8⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 1 4 3 5 7 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 5 9 2 3 4 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 7 8 0 2 3 5

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 8 9 0 1 4 5

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (1,2,6,8)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (4,5,6,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def terms63 : SignedPoly := [((1),[(0,4,5),(4,5,6)]), ((-1023/1000),[(0,4,5)]), ((-1023/1000),[(0,5,6)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 6) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63]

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
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   clause46_holds S hs,
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   clause63_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[74, 68, 44],⟨areaIndex (0,2,5),true,(155241/500000)⟩⟩, .regular ⟨.polynomial 1,[70, 67, 32],⟨areaIndex (0,4,5),true,(17921/62500)⟩⟩,
   .regular ⟨.polynomial 2,[69, 67, 28],⟨areaIndex (0,5,9),true,(7157/15625)⟩⟩, .regular ⟨.polynomial 3,[38, 37, 31],⟨areaIndex (3,5,6),true,(36443/100000)⟩⟩,
   .regular ⟨.polynomial 4,[35, 33, 29],⟨areaIndex (4,5,9),true,(320203/1000000)⟩⟩, .regular ⟨.polynomial 4,[5, 36, 30],⟨areaIndex (4,8,9),false,(37533/100000)⟩⟩,
   .regular ⟨.polynomial 5,[70, 61, 69, 65, 22],⟨areaIndex (1,2,6),true,(99489/1000000)⟩⟩, .regular ⟨.polynomial 6,[67, 62, 66, 63, 23],⟨areaIndex (1,5,6),true,(18511/100000)⟩⟩,
   .regular ⟨.polynomial 7,[84, 53, 83, 55, 16],⟨areaIndex (0,2,7),true,(26179/125000)⟩⟩, .regular ⟨.polynomial 8,[73, 54, 72, 56, 17],⟨areaIndex (1,2,7),true,(14767/125000)⟩⟩,
   .regular ⟨.polynomial 9,[59, 55, 57, 56, 18],⟨areaIndex (2,5,7),true,(209721/1000000)⟩⟩, .regular ⟨.polynomial 10,[92, 42, 80, 67, 32],⟨areaIndex (1,4,8),true,(21689/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(21689/200000)⟩, ⟨areaIndex (2,5,7),true,(209721/1000000)⟩, ⟨areaIndex (1,2,7),true,(14767/125000)⟩,
   ⟨areaIndex (0,2,7),true,(26179/125000)⟩, ⟨areaIndex (1,5,6),true,(18511/100000)⟩, ⟨areaIndex (1,2,6),true,(99489/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(37533/100000)⟩, ⟨areaIndex (4,5,9),true,(320203/1000000)⟩, ⟨areaIndex (3,5,6),true,(36443/100000)⟩,
   ⟨areaIndex (0,5,9),true,(7157/15625)⟩, ⟨areaIndex (0,4,5),true,(17921/62500)⟩, ⟨areaIndex (0,2,5),true,(155241/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[82, 43, 81, 44, 33],⟨areaIndex (4,7,8),true,(6707/62500)⟩⟩, .regular ⟨.polynomial 12,[1, 8, 67, 44, 26],⟨areaIndex (4,8,9),true,(85157/500000)⟩⟩,
   .regular ⟨.polynomial 13,[12, 39, 11, 45, 14],⟨areaIndex (0,5,8),true,(61697/500000)⟩⟩, .regular ⟨.polynomial 14,[93, 1, 84, 66, 33],⟨areaIndex (1,4,8),true,(118003/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[73, 43, 68, 51, 27],⟨areaIndex (3,7,8),true,(101897/500000)⟩⟩, .regular ⟨.polynomial 16,[74, 42, 68, 52, 28],⟨areaIndex (3,8,9),true,(157751/500000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 43, 69, 49, 12],⟨areaIndex (1,5,8),true,(201199/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 44, 70, 50, 30],⟨areaIndex (4,8,9),true,(218571/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[97, 44, 85, 71, 38],⟨areaIndex (1,7,9),true,(27833/250000)⟩⟩, .regular ⟨.polynomial 19,[75, 45, 0, 1, 30],⟨areaIndex (4,7,9),true,(121023/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[61, 102, 77, 94, 81, 20, 38],⟨areaIndex (0,5,6),true,(69601/500000)⟩⟩, .regular ⟨.polynomial 21,[96, 4, 60, 103, 92, 83, 36],⟨areaIndex (0,3,8),true,(252999/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(252999/1000000)⟩, ⟨areaIndex (0,5,6),true,(69601/500000)⟩, ⟨areaIndex (4,7,9),true,(121023/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(27833/250000)⟩, ⟨areaIndex (4,8,9),true,(218571/1000000)⟩, ⟨areaIndex (1,5,8),true,(201199/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(157751/500000)⟩, ⟨areaIndex (3,7,8),true,(101897/500000)⟩, ⟨areaIndex (1,4,8),true,(118003/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(61697/500000)⟩, ⟨areaIndex (4,8,9),true,(85157/500000)⟩, ⟨areaIndex (4,7,8),true,(6707/62500)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[50, 99, 89, 70, 21, 69, 29],⟨areaIndex (0,5,7),true,(274613/1000000)⟩⟩, .regular ⟨.polynomial 23,[6, 67, 50, 18, 76, 69, 35],⟨areaIndex (2,6,8),true,(99073/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 67, 6, 16, 77, 71, 38],⟨areaIndex (2,7,8),true,(29883/250000)⟩⟩, .regular ⟨.polynomial 25,[103, 59, 99, 72, 26, 65, 34],⟨areaIndex (0,4,7),true,(36619/125000)⟩⟩,
   .regular ⟨.polynomial 26,[24, 73, 72, 66, 76, 60, 35],⟨areaIndex (4,6,7),true,(131051/1000000)⟩⟩, .regular ⟨.polynomial 27,[111, 60, 89, 98, 109, 66, 51],⟨areaIndex (1,4,8),true,(33733/250000)⟩⟩,
   .regular ⟨.polynomial 28,[106, 61, 79, 99, 29, 67, 52],⟨areaIndex (2,4,8),true,(193501/1000000)⟩⟩, .regular ⟨.polynomial 29,[81, 58, 76, 66, 78, 62, 35],⟨areaIndex (3,4,7),true,(165751/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[82, 60, 72, 6, 81, 62, 38],⟨areaIndex (3,6,8),true,(181027/1000000)⟩⟩, .regular ⟨.polynomial 31,[107, 10, 77],⟨areaIndex (0,2,5),true,(162601/500000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 19, 69],⟨areaIndex (0,3,5),true,(469393/1000000)⟩⟩, .regular ⟨.polynomial 33,[104, 20, 66],⟨areaIndex (0,4,5),true,(154697/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(154697/500000)⟩, ⟨areaIndex (0,3,5),true,(469393/1000000)⟩, ⟨areaIndex (0,2,5),true,(162601/500000)⟩,
   ⟨areaIndex (3,6,8),true,(181027/1000000)⟩, ⟨areaIndex (3,4,7),true,(165751/1000000)⟩, ⟨areaIndex (2,4,8),true,(193501/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(33733/250000)⟩, ⟨areaIndex (4,6,7),true,(131051/1000000)⟩, ⟨areaIndex (0,4,7),true,(36619/125000)⟩,
   ⟨areaIndex (2,7,8),true,(29883/250000)⟩, ⟨areaIndex (2,6,8),true,(99073/1000000)⟩, ⟨areaIndex (0,5,7),true,(274613/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[11, 101, 62],⟨areaIndex (0,5,9),true,(460613/1000000)⟩⟩, .regular ⟨.polynomial 35,[30, 29, 81],⟨areaIndex (1,2,5),true,(377599/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[52, 89, 20],⟨areaIndex (1,3,9),true,(34337/100000)⟩⟩, .regular ⟨.polynomial 37,[9, 20, 70],⟨areaIndex (1,4,5),true,(429131/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[95, 93, 11],⟨areaIndex (1,4,7),true,(317051/1000000)⟩⟩, .regular ⟨.polynomial 39,[88, 86, 9],⟨areaIndex (2,3,4),true,(351751/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[87, 83, 20],⟨areaIndex (2,4,9),true,(307023/1000000)⟩⟩, .regular ⟨.polynomial 41,[16, 84, 67],⟨areaIndex (2,8,9),true,(76383/250000)⟩⟩,
   .regular ⟨.polynomial 42,[79, 27, 71],⟨areaIndex (3,5,7),true,(194897/500000)⟩⟩, .regular ⟨.polynomial 43,[80, 27, 70],⟨areaIndex (3,5,9),true,(250751/500000)⟩⟩,
   .regular ⟨.polynomial 44,[77, 33, 73],⟨areaIndex (4,5,7),true,(4583/15625)⟩⟩, .regular ⟨.polynomial 45,[78, 27, 72],⟨areaIndex (4,5,9),true,(404571/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(404571/1000000)⟩, ⟨areaIndex (4,5,7),true,(4583/15625)⟩, ⟨areaIndex (3,5,9),true,(250751/500000)⟩,
   ⟨areaIndex (3,5,7),true,(194897/500000)⟩, ⟨areaIndex (2,8,9),true,(76383/250000)⟩, ⟨areaIndex (2,4,9),true,(307023/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(351751/1000000)⟩, ⟨areaIndex (1,4,7),true,(317051/1000000)⟩, ⟨areaIndex (1,4,5),true,(429131/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(34337/100000)⟩, ⟨areaIndex (1,2,5),true,(377599/1000000)⟩, ⟨areaIndex (0,5,9),true,(460613/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.support 46 ⟨areaIndex (4,5,7), areaIndex (4,5,6), areaIndex (4,6,7), (1023/1000)⟩ [1, 49] ⟨areaIndex (4,6,7),true,(32093/200000)⟩, .regular ⟨.polynomial 47,[89],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[73, 98, 121, 124, 119, 19, 87],⟨areaIndex (4,6,8),true,(52069/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[72, 82, 36, 120, 71, 70],⟨areaIndex (0,8,9),false,(43611/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,5, false⟩,[73, 83, 37, 121, 132, 65],⟨areaIndex (1,5,8),false,(345497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[74, 84, 38, 122, 132, 108, 45],⟨areaIndex (1,6,8),true,(3449/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[75, 85, 39, 123, 45, 99, 43],⟨areaIndex (2,7,8),true,(34241/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[75, 33, 120, 27, 138, 118, 117],⟨areaIndex (1,2,7),true,(31311/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[75, 82, 121, 31, 136, 66],⟨areaIndex (1,5,7),false,(2873/4000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[74, 101, 49, 50, 111, 14, 9],⟨areaIndex (4,6,9),true,(367987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,8,9, true⟩,[75, 102, 50, 51, 109, 14, 83],⟨areaIndex (6,8,9),true,(220061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[75, 98, 114, 118, 139, 24, 23],⟨areaIndex (0,5,6),true,(11221/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(11221/62500)⟩, ⟨areaIndex (6,8,9),true,(220061/1000000)⟩, ⟨areaIndex (4,6,9),true,(367987/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(2873/4000)⟩, ⟨areaIndex (1,2,7),true,(31311/250000)⟩, ⟨areaIndex (2,7,8),true,(34241/250000)⟩,
   ⟨areaIndex (1,6,8),true,(3449/31250)⟩, ⟨areaIndex (1,5,8),false,(345497/1000000)⟩, ⟨areaIndex (0,8,9),false,(43611/62500)⟩,
   ⟨areaIndex (4,6,8),true,(52069/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (4,6,7),true,(32093/200000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 6,4,5, true⟩,[76, 99, 115, 119, 73, 62],⟨areaIndex (4,5,6),false,(221237/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 6,1,9, false⟩,[75, 28, 7, 120, 22, 112],⟨areaIndex (1,6,9),true,(76891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[75, 93, 43, 32, 123, 102],⟨areaIndex (3,4,8),true,(3771/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,7, true⟩,[76, 94, 44, 33, 22, 16],⟨areaIndex (4,7,8),true,(118493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,3,4, false⟩,[76, 6, 2, 119, 125, 100],⟨areaIndex (3,4,6),true,(21341/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 6,3,5, false⟩,[74, 6, 3, 11, 125, 100, 19],⟨areaIndex (3,5,6),true,(95737/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[74, 34, 111, 113, 149, 148, 147],⟨areaIndex (0,1,7),true,(137337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[75, 35, 112, 114, 29, 127, 27],⟨areaIndex (1,5,7),true,(46941/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[76, 36, 113, 115, 18, 108],⟨areaIndex (3,5,7),false,(144109/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[77, 37, 114, 116, 75, 71],⟨areaIndex (4,5,7),false,(218961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[78, 38, 115, 117, 114, 4, 103],⟨areaIndex (5,6,7),true,(87751/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[76, 49, 112, 116, 37, 35, 34],⟨areaIndex (0,5,7),true,(342477/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(342477/1000000)⟩, ⟨areaIndex (5,6,7),true,(87751/500000)⟩, ⟨areaIndex (4,5,7),false,(218961/500000)⟩,
   ⟨areaIndex (3,5,7),false,(144109/250000)⟩, ⟨areaIndex (1,5,7),true,(46941/100000)⟩, ⟨areaIndex (0,1,7),true,(137337/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(95737/250000)⟩, ⟨areaIndex (3,4,6),true,(21341/100000)⟩, ⟨areaIndex (4,7,8),true,(118493/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(3771/40000)⟩, ⟨areaIndex (1,6,9),true,(76891/500000)⟩, ⟨areaIndex (4,5,6),false,(221237/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 99, 55, 107, 154, 152, 5],⟨areaIndex (0,1,8),true,(130161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[4, 100, 56, 108, 88, 131],⟨areaIndex (1,3,8),false,(655401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 101, 57, 109, 134, 6],⟨areaIndex (1,5,8),true,(213791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[6, 102, 58, 110, 123, 119, 118],⟨areaIndex (2,6,8),true,(1922/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[6, 103, 12, 107, 40, 4],⟨areaIndex (0,5,8),true,(27687/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, true⟩,[7, 104, 13, 108, 83, 122],⟨areaIndex (2,4,8),false,(334699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,6, false⟩,[8, 105, 14, 109, 111, 7],⟨areaIndex (5,6,8),true,(96521/1000000)⟩⟩, .regular ⟨.polynomial 0,[153, 19, 123],⟨areaIndex (0,2,5),true,(11423/31250)⟩⟩,
   .regular ⟨.polynomial 1,[149, 3, 111],⟨areaIndex (0,4,5),true,(64887/200000)⟩⟩, .regular ⟨.polynomial 2,[9, 146, 107],⟨areaIndex (0,5,9),true,(528477/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[26, 140, 129],⟨areaIndex (1,2,3),true,(77811/250000)⟩⟩, .regular ⟨.polynomial 49,[53, 8, 114],⟨areaIndex (1,4,5),true,(441723/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(441723/1000000)⟩, ⟨areaIndex (1,2,3),true,(77811/250000)⟩, ⟨areaIndex (0,5,9),true,(528477/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(64887/200000)⟩, ⟨areaIndex (0,2,5),true,(11423/31250)⟩, ⟨areaIndex (5,6,8),true,(96521/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(334699/1000000)⟩, ⟨areaIndex (0,5,8),true,(27687/200000)⟩, ⟨areaIndex (2,6,8),true,(1922/15625)⟩,
   ⟨areaIndex (1,5,8),true,(213791/1000000)⟩, ⟨areaIndex (1,3,8),false,(655401/1000000)⟩, ⟨areaIndex (0,1,8),true,(130161/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 50,[139, 137, 35],⟨areaIndex (1,4,7),true,(69293/200000)⟩⟩, .regular ⟨.polynomial 51,[116, 34, 6],⟨areaIndex (4,5,6),true,(293659/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[117, 22, 113],⟨areaIndex (4,5,7),true,(304493/1000000)⟩⟩, .regular ⟨.polynomial 53,[169, 3, 167, 148, 102],⟨areaIndex (0,1,4),true,(3347/20000)⟩⟩,
   .regular ⟨.polynomial 5,[5, 143, 151, 147, 104],⟨areaIndex (1,2,6),true,(102747/1000000)⟩⟩, .regular ⟨.polynomial 6,[149, 144, 148, 5, 105],⟨areaIndex (1,5,6),true,(94701/500000)⟩⟩,
   .regular ⟨.polynomial 54,[5, 121, 60, 3, 103],⟨areaIndex (4,7,8),true,(62887/500000)⟩⟩, .regular ⟨.polynomial 55,[10, 118, 19, 122, 21],⟨areaIndex (0,5,8),true,(141629/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[6, 119, 123, 21, 22],⟨areaIndex (5,6,8),true,(49817/500000)⟩⟩, .regular ⟨.polynomial 16,[150, 118, 144, 128, 40],⟨areaIndex (3,8,9),true,(63101/200000)⟩⟩,
   .regular ⟨.polynomial 17,[64, 119, 145, 125, 41],⟨areaIndex (4,8,9),true,(223129/1000000)⟩⟩, .regular ⟨.polynomial 19,[149, 119, 74, 0, 104],⟨areaIndex (4,7,9),true,(60857/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(60857/500000)⟩, ⟨areaIndex (4,8,9),true,(223129/1000000)⟩, ⟨areaIndex (3,8,9),true,(63101/200000)⟩,
   ⟨areaIndex (5,6,8),true,(49817/500000)⟩, ⟨areaIndex (0,5,8),true,(141629/1000000)⟩, ⟨areaIndex (4,7,8),true,(62887/500000)⟩,
   ⟨areaIndex (1,5,6),true,(94701/500000)⟩, ⟨areaIndex (1,2,6),true,(102747/1000000)⟩, ⟨areaIndex (0,1,4),true,(3347/20000)⟩,
   ⟨areaIndex (4,5,7),true,(304493/1000000)⟩, ⟨areaIndex (4,5,6),true,(293659/1000000)⟩, ⟨areaIndex (1,4,7),true,(69293/200000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 57,[51, 66, 123, 157, 131, 11, 109],⟨areaIndex (3,7,8),true,(54567/250000)⟩⟩, .regular ⟨.polynomial 27,[179, 128, 157, 166, 177, 34, 119],⟨areaIndex (1,4,8),true,(4221/31250)⟩⟩,
   .regular ⟨.polynomial 28,[174, 129, 147, 167, 18, 35, 20],⟨areaIndex (0,3,5),true,(5059/10000)⟩⟩, .regular ⟨.polynomial 28,[175, 130, 148, 168, 19, 36, 121],⟨areaIndex (2,4,8),true,(100051/500000)⟩⟩,
   .regular ⟨.polynomial 58,[58, 126, 145, 54, 147, 52, 103],⟨areaIndex (3,4,7),true,(176451/1000000)⟩⟩, .regular ⟨.polynomial 30,[59, 8, 141, 25, 150, 50, 107],⟨areaIndex (3,6,8),true,(101623/500000)⟩⟩,
   .regular ⟨.polynomial 59,[178, 129, 3, 47, 22, 5, 52],⟨areaIndex (0,7,8),true,(736/3125)⟩⟩, .regular ⟨.polynomial 60,[15, 128, 22, 154, 183, 8, 116],⟨areaIndex (0,8,9),true,(89723/200000)⟩⟩,
   .regular ⟨.polynomial 33,[173, 12, 135],⟨areaIndex (0,4,5),true,(327629/1000000)⟩⟩, .regular ⟨.polynomial 35,[16, 15, 149],⟨areaIndex (1,2,5),true,(385149/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[17, 52, 30],⟨areaIndex (1,2,8),true,(336123/1000000)⟩⟩, .regular ⟨.polynomial 36,[33, 158, 13],⟨areaIndex (1,3,9),true,(44263/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(44263/125000)⟩, ⟨areaIndex (1,2,8),true,(336123/1000000)⟩, ⟨areaIndex (1,2,5),true,(385149/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(327629/1000000)⟩, ⟨areaIndex (0,8,9),true,(89723/200000)⟩, ⟨areaIndex (0,7,8),true,(736/3125)⟩,
   ⟨areaIndex (3,6,8),true,(101623/500000)⟩, ⟨areaIndex (3,4,7),true,(176451/1000000)⟩, ⟨areaIndex (2,4,8),true,(100051/500000)⟩,
   ⟨areaIndex (0,3,5),true,(5059/10000)⟩, ⟨areaIndex (1,4,8),true,(4221/31250)⟩, ⟨areaIndex (3,7,8),true,(54567/250000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 37,[10, 33, 139],⟨areaIndex (1,4,5),true,(441863/1000000)⟩⟩, .regular ⟨.polynomial 39,[156, 154, 8],⟨areaIndex (2,3,4),true,(362451/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[145, 13, 137],⟨areaIndex (3,5,7),true,(101067/250000)⟩⟩, .regular ⟨.polynomial 43,[146, 17, 136],⟨areaIndex (3,5,9),true,(100301/200000)⟩⟩,
   .regular ⟨.polynomial 62,[143, 61, 19],⟨areaIndex (4,5,6),true,(74193/250000)⟩⟩, .regular ⟨.polynomial 44,[144, 22, 140],⟨areaIndex (4,5,7),true,(155887/500000)⟩⟩,
   .regular ⟨.polynomial 45,[145, 19, 139],⟨areaIndex (4,5,9),true,(409129/1000000)⟩⟩, .support 46 ⟨areaIndex (4,5,7), areaIndex (4,5,6), areaIndex (4,6,7), (1023/1000)⟩ [1, 54] ⟨areaIndex (4,6,7),true,(176923/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[139, 164, 187, 190, 185, 16, 53],⟨areaIndex (4,6,8),true,(105011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[138, 148, 25, 186, 196, 172, 27],⟨areaIndex (1,6,8),true,(55589/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[66, 142, 183, 15, 201, 11, 180],⟨areaIndex (1,2,7),true,(125403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[135, 54, 174, 178, 199, 20, 14],⟨areaIndex (0,5,6),true,(187527/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(187527/1000000)⟩, ⟨areaIndex (1,2,7),true,(125403/1000000)⟩, ⟨areaIndex (1,6,8),true,(55589/500000)⟩,
   ⟨areaIndex (4,6,8),true,(105011/1000000)⟩, ⟨areaIndex (4,6,7),true,(176923/1000000)⟩, ⟨areaIndex (4,5,9),true,(409129/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(155887/500000)⟩, ⟨areaIndex (4,5,6),true,(74193/250000)⟩, ⟨areaIndex (3,5,9),true,(100301/200000)⟩,
   ⟨areaIndex (3,5,7),true,(101067/250000)⟩, ⟨areaIndex (2,3,4),true,(362451/1000000)⟩, ⟨areaIndex (1,4,5),true,(441863/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 6,1,5, true⟩,[136, 55, 175, 179, 180, 11],⟨areaIndex (1,5,6),true,(189423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 6,1,9, false⟩,[47, 19, 3, 180, 13, 172],⟨areaIndex (1,6,9),true,(31709/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[135, 153, 47, 24, 183, 162],⟨areaIndex (3,4,8),true,(47149/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,7, true⟩,[136, 154, 48, 25, 38, 9],⟨areaIndex (4,7,8),true,(25507/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[136, 28, 103, 39, 51, 193, 20],⟨areaIndex (0,7,8),true,(48733/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,8,9, true⟩,[68, 54, 178, 4, 176, 150, 149],⟨areaIndex (6,8,9),true,(59963/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 6,3,5, false⟩,[135, 0, 4, 8, 186, 161, 14],⟨areaIndex (3,5,6),true,(201977/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[135, 26, 172, 174, 210, 209, 39],⟨areaIndex (0,1,7),true,(138129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[136, 27, 173, 175, 22, 188, 19],⟨areaIndex (1,5,7),true,(476549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[137, 28, 174, 176, 173, 2, 16],⟨areaIndex (5,6,7),true,(11389/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[135, 34, 171, 175, 50, 25, 48],⟨areaIndex (0,5,7),true,(187931/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[62, 158, 34, 166, 213, 211, 3],⟨areaIndex (0,1,8),true,(130289/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(130289/1000000)⟩, ⟨areaIndex (0,5,7),true,(187931/500000)⟩, ⟨areaIndex (5,6,7),true,(11389/62500)⟩,
   ⟨areaIndex (1,5,7),true,(476549/1000000)⟩, ⟨areaIndex (0,1,7),true,(138129/1000000)⟩, ⟨areaIndex (3,5,6),true,(201977/500000)⟩,
   ⟨areaIndex (6,8,9),true,(59963/250000)⟩, ⟨areaIndex (0,7,8),true,(48733/200000)⟩, ⟨areaIndex (4,7,8),true,(25507/200000)⟩,
   ⟨areaIndex (3,4,8),true,(47149/500000)⟩, ⟨areaIndex (1,6,9),true,(31709/200000)⟩, ⟨areaIndex (1,5,6),true,(189423/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[63, 159, 35, 167, 192, 3],⟨areaIndex (1,5,8),true,(107471/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[63, 160, 9, 164, 28, 2],⟨areaIndex (0,5,8),true,(149397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,6, false⟩,[64, 161, 10, 165, 21, 4],⟨areaIndex (5,6,8),true,(50861/500000)⟩⟩, .regular ⟨.polynomial 0,[209, 15, 179],⟨areaIndex (0,2,5),true,(373527/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[205, 2, 167],⟨areaIndex (0,4,5),true,(335397/1000000)⟩⟩, .regular ⟨.polynomial 2,[6, 202, 163],⟨areaIndex (0,5,9),true,(280931/500000)⟩⟩,
   .regular ⟨.polynomial 48,[19, 196, 185],⟨areaIndex (1,2,3),true,(311403/1000000)⟩⟩, .regular ⟨.polynomial 49,[41, 6, 170],⟨areaIndex (1,4,5),true,(221507/500000)⟩⟩,
   .regular ⟨.polynomial 50,[195, 193, 24],⟨areaIndex (1,4,7),true,(362923/1000000)⟩⟩, .regular ⟨.polynomial 51,[172, 24, 6],⟨areaIndex (4,5,6),true,(299733/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[173, 18, 169],⟨areaIndex (4,5,7),true,(62707/200000)⟩⟩, .regular ⟨.polynomial 53,[225, 3, 223, 204, 158],⟨areaIndex (0,1,4),true,(83857/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(83857/500000)⟩, ⟨areaIndex (4,5,7),true,(62707/200000)⟩, ⟨areaIndex (4,5,6),true,(299733/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(362923/1000000)⟩, ⟨areaIndex (1,4,5),true,(221507/500000)⟩, ⟨areaIndex (1,2,3),true,(311403/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(280931/500000)⟩, ⟨areaIndex (0,4,5),true,(335397/1000000)⟩, ⟨areaIndex (0,2,5),true,(373527/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(50861/500000)⟩, ⟨areaIndex (0,5,8),true,(149397/1000000)⟩, ⟨areaIndex (1,5,8),true,(107471/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 5,[5, 199, 207, 203, 160],⟨areaIndex (1,2,6),true,(10277/100000)⟩⟩, .regular ⟨.polynomial 6,[205, 200, 204, 5, 161],⟨areaIndex (1,5,6),true,(189591/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[5, 177, 48, 3, 159],⟨areaIndex (4,7,8),true,(130569/1000000)⟩⟩, .regular ⟨.polynomial 55,[10, 174, 16, 178, 77],⟨areaIndex (0,5,8),true,(151047/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[6, 175, 179, 18, 78],⟨areaIndex (5,6,8),true,(102351/1000000)⟩⟩, .regular ⟨.polynomial 17,[51, 174, 200, 180, 96],⟨areaIndex (4,8,9),true,(223167/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[204, 174, 129, 0, 159],⟨areaIndex (4,7,9),true,(121719/1000000)⟩⟩, .regular ⟨.polynomial 57,[40, 53, 178, 212, 186, 10, 164],⟨areaIndex (3,7,8),true,(112171/500000)⟩⟩,
   .regular ⟨.polynomial 27,[234, 183, 212, 221, 232, 29, 174],⟨areaIndex (1,4,8),true,(67537/500000)⟩⟩, .regular ⟨.polynomial 28,[229, 184, 202, 222, 17, 30, 175],⟨areaIndex (2,4,8),true,(201003/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[44, 180, 199, 42, 201, 39, 157],⟨areaIndex (3,4,7),true,(5581/31250)⟩⟩, .regular ⟨.polynomial 30,[45, 6, 195, 79, 204, 38, 161],⟨areaIndex (3,6,8),true,(103823/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(103823/500000)⟩, ⟨areaIndex (3,4,7),true,(5581/31250)⟩, ⟨areaIndex (2,4,8),true,(201003/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(67537/500000)⟩, ⟨areaIndex (3,7,8),true,(112171/500000)⟩, ⟨areaIndex (4,7,9),true,(121719/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(223167/1000000)⟩, ⟨areaIndex (5,6,8),true,(102351/1000000)⟩, ⟨areaIndex (0,5,8),true,(151047/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(130569/1000000)⟩, ⟨areaIndex (1,5,6),true,(189591/1000000)⟩, ⟨areaIndex (1,2,6),true,(10277/100000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 60,[12, 181, 19, 207, 236, 6, 169],⟨areaIndex (0,8,9),true,(461731/1000000)⟩⟩, .regular ⟨.polynomial 33,[226, 9, 188],⟨areaIndex (0,4,5),true,(337047/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[13, 12, 202],⟨areaIndex (1,2,5),true,(385361/1000000)⟩⟩, .regular ⟨.polynomial 61,[14, 41, 83],⟨areaIndex (1,2,8),true,(84239/250000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 27, 191],⟨areaIndex (1,4,5),true,(55377/125000)⟩⟩, .regular ⟨.polynomial 39,[208, 206, 6],⟨areaIndex (2,3,4),true,(22787/62500)⟩⟩,
   .regular ⟨.polynomial 42,[197, 10, 189],⟨areaIndex (3,5,7),true,(205171/500000)⟩⟩, .regular ⟨.polynomial 62,[194, 46, 14],⟨areaIndex (4,5,6),true,(150181/500000)⟩⟩,
   .regular ⟨.polynomial 44,[195, 17, 191],⟨areaIndex (4,5,7),true,(316569/1000000)⟩⟩, .regular ⟨.polynomial 45,[196, 15, 190],⟨areaIndex (4,5,9),true,(409167/1000000)⟩⟩,
   .support 63 ⟨areaIndex (0,4,5), areaIndex (4,5,6), areaIndex (0,5,6), (1023/1000)⟩ [8, 105] ⟨areaIndex (0,5,6),true,(38253/200000)⟩, .support 46 ⟨areaIndex (4,5,7), areaIndex (4,5,6), areaIndex (4,6,7), (1023/1000)⟩ [2, 106] ⟨areaIndex (4,6,7),true,(44911/250000)⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(44911/250000)⟩, ⟨areaIndex (0,5,6),true,(38253/200000)⟩, ⟨areaIndex (4,5,9),true,(409167/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(316569/1000000)⟩, ⟨areaIndex (4,5,6),true,(150181/500000)⟩, ⟨areaIndex (3,5,7),true,(205171/500000)⟩,
   ⟨areaIndex (2,3,4),true,(22787/62500)⟩, ⟨areaIndex (1,4,5),true,(55377/125000)⟩, ⟨areaIndex (1,2,8),true,(84239/250000)⟩,
   ⟨areaIndex (1,2,5),true,(385361/1000000)⟩, ⟨areaIndex (0,4,5),true,(337047/1000000)⟩, ⟨areaIndex (0,8,9),true,(461731/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[191, 216, 239, 242, 237, 14, 45],⟨areaIndex (4,6,8),true,(105113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[190, 200, 21, 238, 248, 224, 23],⟨areaIndex (1,6,8),true,(111213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[118, 194, 235, 45, 253, 10, 232],⟨areaIndex (1,2,7),true,(62757/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 6,1,9, false⟩,[97, 15, 1, 230, 63, 222],⟨areaIndex (1,6,9),true,(158563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,4,7, true⟩,[185, 203, 39, 19, 31, 7],⟨areaIndex (4,7,8),true,(131273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[185, 22, 152, 32, 41, 242, 16],⟨areaIndex (0,7,8),true,(128101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,8,9, true⟩,[117, 44, 227, 28, 225, 199, 198],⟨areaIndex (6,8,9),true,(245477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 6,3,5, false⟩,[184, 0, 3, 5, 235, 210, 63],⟨areaIndex (3,5,6),true,(51227/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[184, 21, 221, 223, 17, 236, 15],⟨areaIndex (1,5,7),true,(476887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[185, 22, 222, 224, 221, 1, 13],⟨areaIndex (5,6,7),true,(91931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[183, 27, 219, 223, 42, 20, 40],⟨areaIndex (0,5,7),true,(12173/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[110, 206, 27, 214, 239, 2],⟨areaIndex (1,5,8),true,(214997/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(214997/1000000)⟩, ⟨areaIndex (0,5,7),true,(12173/31250)⟩, ⟨areaIndex (5,6,7),true,(91931/500000)⟩,
   ⟨areaIndex (1,5,7),true,(476887/1000000)⟩, ⟨areaIndex (3,5,6),true,(51227/125000)⟩, ⟨areaIndex (6,8,9),true,(245477/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(128101/500000)⟩, ⟨areaIndex (4,7,8),true,(131273/1000000)⟩, ⟨areaIndex (1,6,9),true,(158563/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(62757/500000)⟩, ⟨areaIndex (1,6,8),true,(111213/1000000)⟩, ⟨areaIndex (4,6,8),true,(105113/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[110, 207, 7, 211, 22, 1],⟨areaIndex (0,5,8),true,(154301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,6, false⟩,[111, 208, 8, 212, 17, 3],⟨areaIndex (5,6,8),true,(6427/62500)⟩⟩,
   .regular ⟨.polynomial 0,[256, 15, 226],⟨areaIndex (0,2,5),true,(75453/200000)⟩⟩, .regular ⟨.polynomial 1,[252, 2, 214],⟨areaIndex (0,4,5),true,(340301/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 249, 210],⟨areaIndex (0,5,9),true,(35971/62500)⟩⟩, .regular ⟨.polynomial 48,[14, 243, 232],⟨areaIndex (1,2,3),true,(155757/500000)⟩⟩,
   .regular ⟨.polynomial 49,[33, 6, 217],⟨areaIndex (1,4,5),true,(443071/1000000)⟩⟩, .regular ⟨.polynomial 50,[242, 240, 19],⟨areaIndex (1,4,7),true,(91411/250000)⟩⟩,
   .regular ⟨.polynomial 51,[219, 19, 6],⟨areaIndex (4,5,6),true,(60189/200000)⟩⟩, .regular ⟨.polynomial 52,[220, 16, 216],⟨areaIndex (4,5,7),true,(317273/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[4, 245, 253, 249, 206],⟨areaIndex (1,2,6),true,(51393/500000)⟩⟩, .regular ⟨.polynomial 6,[251, 246, 250, 4, 207],⟨areaIndex (1,5,6),true,(189599/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,5,6),true,(189599/1000000)⟩, ⟨areaIndex (1,2,6),true,(51393/500000)⟩, ⟨areaIndex (4,5,7),true,(317273/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(60189/200000)⟩, ⟨areaIndex (1,4,7),true,(91411/250000)⟩, ⟨areaIndex (1,4,5),true,(443071/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(155757/500000)⟩, ⟨areaIndex (0,5,9),true,(35971/62500)⟩, ⟨areaIndex (0,4,5),true,(340301/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(75453/200000)⟩, ⟨areaIndex (5,6,8),true,(6427/62500)⟩, ⟨areaIndex (0,5,8),true,(154301/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 54,[4, 223, 39, 2, 205],⟨areaIndex (4,7,8),true,(131871/1000000)⟩⟩, .regular ⟨.polynomial 55,[9, 220, 14, 224, 123],⟨areaIndex (0,5,8),true,(9687/62500)⟩⟩,
   .regular ⟨.polynomial 56,[5, 221, 225, 16, 124],⟨areaIndex (5,6,8),true,(25739/250000)⟩⟩, .regular ⟨.polynomial 17,[42, 220, 246, 226, 142],⟨areaIndex (4,8,9),true,(3487/15625)⟩⟩,
   .regular ⟨.polynomial 19,[250, 220, 175, 0, 205],⟨areaIndex (4,7,9),true,(3043/25000)⟩⟩, .regular ⟨.polynomial 57,[34, 44, 224, 258, 232, 9, 210],⟨areaIndex (3,7,8),true,(45237/200000)⟩⟩,
   .regular ⟨.polynomial 28,[274, 229, 247, 267, 15, 75, 220],⟨areaIndex (2,4,8),true,(201419/1000000)⟩⟩, .regular ⟨.polynomial 58,[37, 225, 244, 87, 246, 33, 202],⟨areaIndex (3,4,7),true,(178897/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[38, 5, 240, 124, 249, 31, 206],⟨areaIndex (3,6,8),true,(52121/250000)⟩⟩, .regular ⟨.polynomial 33,[270, 7, 232],⟨areaIndex (0,4,5),true,(5328/15625)⟩⟩,
   .regular ⟨.polynomial 35,[11, 10, 246],⟨areaIndex (1,2,5),true,(77077/200000)⟩⟩, .regular ⟨.polynomial 61,[12, 33, 127],⟨areaIndex (1,2,8),true,(337007/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(337007/1000000)⟩, ⟨areaIndex (1,2,5),true,(77077/200000)⟩, ⟨areaIndex (0,4,5),true,(5328/15625)⟩,
   ⟨areaIndex (3,6,8),true,(52121/250000)⟩, ⟨areaIndex (3,4,7),true,(178897/1000000)⟩, ⟨areaIndex (2,4,8),true,(201419/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(45237/200000)⟩, ⟨areaIndex (4,7,9),true,(3043/25000)⟩, ⟨areaIndex (4,8,9),true,(3487/15625)⟩,
   ⟨areaIndex (5,6,8),true,(25739/250000)⟩, ⟨areaIndex (0,5,8),true,(9687/62500)⟩, ⟨areaIndex (4,7,8),true,(131871/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 39,[251, 249, 4],⟨areaIndex (2,3,4),true,(364897/1000000)⟩⟩, .regular ⟨.polynomial 40,[250, 246, 8],⟨areaIndex (2,4,9),true,(7693/25000)⟩⟩,
   .regular ⟨.polynomial 62,[237, 37, 11],⟨areaIndex (4,5,6),true,(301069/1000000)⟩⟩, .regular ⟨.polynomial 44,[238, 14, 234],⟨areaIndex (4,5,7),true,(317871/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[239, 12, 233],⟨areaIndex (4,5,9),true,(25573/62500)⟩⟩, .support 63 ⟨areaIndex (0,4,5), areaIndex (4,5,6), areaIndex (0,5,6), (1023/1000)⟩ [7, 148] ⟨areaIndex (0,5,6),true,(6047/31250)⟩,
   .support 46 ⟨areaIndex (4,5,7), areaIndex (4,5,6), areaIndex (4,6,7), (1023/1000)⟩ [2, 149] ⟨areaIndex (4,6,7),true,(180383/1000000)⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[234, 259, 282, 285, 280, 12, 88],⟨areaIndex (4,6,8),true,(105159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[233, 243, 18, 281, 291, 267, 20],⟨areaIndex (1,6,8),true,(22243/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[161, 237, 278, 39, 296, 9, 275],⟨areaIndex (1,2,7),true,(125521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 6,1,9, false⟩,[140, 13, 1, 273, 106, 265],⟨areaIndex (1,6,9),true,(31713/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,7, true⟩,[228, 246, 35, 62, 27, 7],⟨areaIndex (4,7,8),true,(132009/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(132009/1000000)⟩, ⟨areaIndex (1,6,9),true,(31713/200000)⟩, ⟨areaIndex (1,2,7),true,(125521/1000000)⟩,
   ⟨areaIndex (1,6,8),true,(22243/200000)⟩, ⟨areaIndex (4,6,8),true,(105159/1000000)⟩, ⟨areaIndex (4,6,7),true,(180383/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(6047/31250)⟩, ⟨areaIndex (4,5,9),true,(25573/62500)⟩, ⟨areaIndex (4,5,7),true,(317871/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(301069/1000000)⟩, ⟨areaIndex (2,4,9),true,(7693/25000)⟩, ⟨areaIndex (2,3,4),true,(364897/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 6,8,9, true⟩,[159, 38, 269, 24, 267, 241, 240],⟨areaIndex (6,8,9),true,(246847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 6,3,5, false⟩,[226, 0, 2, 4, 277, 252, 105],⟨areaIndex (3,5,6),true,(10281/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[226, 18, 263, 265, 15, 278, 31],⟨areaIndex (1,5,7),true,(476913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[227, 19, 264, 266, 263, 1, 12],⟨areaIndex (5,6,7),true,(184231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[225, 23, 261, 265, 37, 18, 35],⟨areaIndex (0,5,7),true,(395303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[152, 248, 23, 256, 281, 2],⟨areaIndex (1,5,8),true,(215001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[152, 249, 6, 253, 20, 1],⟨areaIndex (0,5,8),true,(39091/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,6, false⟩,[153, 250, 7, 254, 16, 3],⟨areaIndex (5,6,8),true,(103061/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[298, 14, 268],⟨areaIndex (0,2,5),true,(23719/62500)⟩⟩, .regular ⟨.polynomial 1,[294, 2, 256],⟨areaIndex (0,4,5),true,(85591/250000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 291, 252],⟨areaIndex (0,5,9),true,(581303/1000000)⟩⟩, .regular ⟨.polynomial 48,[13, 285, 274],⟨areaIndex (1,2,3),true,(311521/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(311521/1000000)⟩, ⟨areaIndex (0,5,9),true,(581303/1000000)⟩, ⟨areaIndex (0,4,5),true,(85591/250000)⟩,
   ⟨areaIndex (0,2,5),true,(23719/62500)⟩, ⟨areaIndex (5,6,8),true,(103061/1000000)⟩, ⟨areaIndex (0,5,8),true,(39091/250000)⟩,
   ⟨areaIndex (1,5,8),true,(215001/1000000)⟩, ⟨areaIndex (0,5,7),true,(395303/1000000)⟩, ⟨areaIndex (5,6,7),true,(184231/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(476913/1000000)⟩, ⟨areaIndex (3,5,6),true,(10281/25000)⟩, ⟨areaIndex (6,8,9),true,(246847/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 49,[75, 6, 259],⟨areaIndex (1,4,5),true,(17723/40000)⟩⟩, .regular ⟨.polynomial 50,[284, 282, 18],⟨areaIndex (1,4,7),true,(366383/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[261, 18, 6],⟨areaIndex (4,5,6),true,(15061/50000)⟩⟩, .regular ⟨.polynomial 52,[262, 15, 258],⟨areaIndex (4,5,7),true,(318009/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[4, 287, 295, 291, 248],⟨areaIndex (1,2,6),true,(102787/1000000)⟩⟩, .regular ⟨.polynomial 6,[293, 288, 292, 4, 249],⟨areaIndex (1,5,6),true,(237/1250)⟩⟩,
   .regular ⟨.polynomial 54,[4, 265, 81, 2, 247],⟨areaIndex (4,7,8),true,(132159/1000000)⟩⟩, .regular ⟨.polynomial 55,[9, 262, 14, 266, 165],⟨areaIndex (0,5,8),true,(31331/200000)⟩⟩,
   .regular ⟨.polynomial 56,[5, 263, 267, 16, 166],⟨areaIndex (5,6,8),true,(103093/1000000)⟩⟩, .regular ⟨.polynomial 28,[313, 268, 286, 306, 12, 114, 259],⟨areaIndex (2,4,8),true,(201669/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[33, 264, 283, 126, 285, 29, 241],⟨areaIndex (3,4,7),true,(8947/50000)⟩⟩, .regular ⟨.polynomial 33,[308, 3, 270],⟨areaIndex (0,4,5),true,(68531/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(68531/200000)⟩, ⟨areaIndex (3,4,7),true,(8947/50000)⟩, ⟨areaIndex (2,4,8),true,(201669/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(103093/1000000)⟩, ⟨areaIndex (0,5,8),true,(31331/200000)⟩, ⟨areaIndex (4,7,8),true,(132159/1000000)⟩,
   ⟨areaIndex (1,5,6),true,(237/1250)⟩, ⟨areaIndex (1,2,6),true,(102787/1000000)⟩, ⟨areaIndex (4,5,7),true,(318009/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(15061/50000)⟩, ⟨areaIndex (1,4,7),true,(366383/1000000)⟩, ⟨areaIndex (1,4,5),true,(17723/40000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 39,[287, 285, 1],⟨areaIndex (2,3,4),true,(18247/50000)⟩⟩, .regular ⟨.polynomial 62,[272, 29, 4],⟨areaIndex (4,5,6),true,(75313/250000)⟩⟩,
   .regular ⟨.polynomial 44,[273, 7, 269],⟨areaIndex (4,5,7),true,(318159/1000000)⟩⟩, .support 63 ⟨areaIndex (0,4,5), areaIndex (4,5,6), areaIndex (0,5,6), (1023/1000)⟩ [3, 182] ⟨areaIndex (0,5,6),true,(194447/1000000)⟩,
   .support 46 ⟨areaIndex (4,5,7), areaIndex (4,5,6), areaIndex (4,6,7), (1023/1000)⟩ [1, 183] ⟨areaIndex (4,6,7),true,(90273/500000)⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[268, 293, 316, 319, 314, 7, 122],⟨areaIndex (4,6,8),true,(105187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[263, 290, 12, 13, 300, 40, 37],⟨areaIndex (4,6,9),true,(184781/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,7, true⟩,[260, 278, 25, 94, 17, 4],⟨areaIndex (4,7,8),true,(66097/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,8,9, true⟩,[191, 28, 301, 14, 299, 273, 272],⟨areaIndex (6,8,9),true,(61789/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 6,3,5, false⟩,[258, 0, 34, 36, 309, 284, 137],⟨areaIndex (3,5,6),true,(411561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[258, 11, 295, 297, 294, 0, 8],⟨areaIndex (5,6,7),true,(184319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[256, 54, 292, 296, 26, 11, 24],⟨areaIndex (0,5,7),true,(397901/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(397901/1000000)⟩, ⟨areaIndex (5,6,7),true,(184319/1000000)⟩, ⟨areaIndex (3,5,6),true,(411561/1000000)⟩,
   ⟨areaIndex (6,8,9),true,(61789/250000)⟩, ⟨areaIndex (4,7,8),true,(66097/500000)⟩, ⟨areaIndex (4,6,9),true,(184781/500000)⟩,
   ⟨areaIndex (4,6,8),true,(105187/1000000)⟩, ⟨areaIndex (4,6,7),true,(90273/500000)⟩, ⟨areaIndex (0,5,6),true,(194447/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(318159/1000000)⟩, ⟨areaIndex (4,5,6),true,(75313/250000)⟩, ⟨areaIndex (2,3,4),true,(18247/50000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[182, 279, 4, 283, 12, 0],⟨areaIndex (0,5,8),true,(157269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,6, false⟩,[183, 280, 5, 284, 11, 2],⟨areaIndex (5,6,8),true,(103119/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[328, 10, 298],⟨areaIndex (0,2,5),true,(380447/1000000)⟩⟩, .regular ⟨.polynomial 1,[324, 2, 286],⟨areaIndex (0,4,5),true,(343269/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 321, 282],⟨areaIndex (0,5,9),true,(583901/1000000)⟩⟩, .regular ⟨.polynomial 50,[312, 310, 12],⟨areaIndex (1,4,7),true,(183273/500000)⟩⟩,
   .regular ⟨.polynomial 51,[289, 12, 4],⟨areaIndex (4,5,6),true,(150653/500000)⟩⟩, .regular ⟨.polynomial 52,[290, 11, 286],⟨areaIndex (4,5,7),true,(159097/500000)⟩⟩,
   .regular ⟨.polynomial 54,[2, 291, 107, 0, 273],⟨areaIndex (4,7,8),true,(33057/250000)⟩⟩, .regular ⟨.polynomial 55,[5, 288, 9, 292, 191],⟨areaIndex (0,5,8),true,(157399/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[3, 289, 293, 11, 192],⟨areaIndex (5,6,8),true,(10313/100000)⟩⟩, .regular ⟨.polynomial 28,[339, 294, 312, 332, 8, 140, 285],⟨areaIndex (2,4,8),true,(100887/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(100887/500000)⟩, ⟨areaIndex (5,6,8),true,(10313/100000)⟩, ⟨areaIndex (0,5,8),true,(157399/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(33057/250000)⟩, ⟨areaIndex (4,5,7),true,(159097/500000)⟩, ⟨areaIndex (4,5,6),true,(150653/500000)⟩,
   ⟨areaIndex (1,4,7),true,(183273/500000)⟩, ⟨areaIndex (0,5,9),true,(583901/1000000)⟩, ⟨areaIndex (0,4,5),true,(343269/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(380447/1000000)⟩, ⟨areaIndex (5,6,8),true,(103119/1000000)⟩, ⟨areaIndex (0,5,8),true,(157269/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 58,[23, 290, 309, 152, 311, 55, 267],⟨areaIndex (3,4,7),true,(89473/500000)⟩⟩, .regular ⟨.polynomial 33,[334, 3, 296],⟨areaIndex (0,4,5),true,(343399/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[313, 311, 1],⟨areaIndex (2,3,4),true,(182473/500000)⟩⟩, .regular ⟨.polynomial 62,[298, 21, 4],⟨areaIndex (4,5,6),true,(301317/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[299, 7, 295],⟨areaIndex (4,5,7),true,(79557/250000)⟩⟩, .support 63 ⟨areaIndex (0,4,5), areaIndex (4,5,6), areaIndex (0,5,6), (1023/1000)⟩ [3, 208] ⟨areaIndex (0,5,6),true,(19487/100000)⟩,
   .support 46 ⟨areaIndex (4,5,7), areaIndex (4,5,6), areaIndex (4,6,7), (1023/1000)⟩ [1, 209] ⟨areaIndex (4,6,7),true,(90293/500000)⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[294, 319, 342, 345, 340, 7, 148],⟨areaIndex (4,6,8),true,(105199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,4,7, true⟩,[285, 303, 50, 119, 14, 3],⟨areaIndex (4,7,8),true,(33059/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,8,9, true⟩,[216, 22, 326, 39, 324, 298, 297],⟨areaIndex (6,8,9),true,(24723/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 6,3,5, false⟩,[283, 0, 59, 61, 334, 309, 162],⟨areaIndex (3,5,6),true,(411637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[283, 10, 320, 322, 319, 0, 7],⟨areaIndex (5,6,7),true,(184343/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(184343/1000000)⟩, ⟨areaIndex (3,5,6),true,(411637/1000000)⟩, ⟨areaIndex (6,8,9),true,(24723/100000)⟩,
   ⟨areaIndex (4,7,8),true,(33059/250000)⟩, ⟨areaIndex (4,6,8),true,(105199/1000000)⟩, ⟨areaIndex (4,6,7),true,(90293/500000)⟩,
   ⟨areaIndex (0,5,6),true,(19487/100000)⟩, ⟨areaIndex (4,5,7),true,(79557/250000)⟩, ⟨areaIndex (4,5,6),true,(301317/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(182473/500000)⟩, ⟨areaIndex (0,4,5),true,(343399/1000000)⟩, ⟨areaIndex (3,4,7),true,(89473/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[281, 79, 317, 321, 21, 10, 19],⟨areaIndex (0,5,7),true,(399053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[207, 304, 4, 308, 11, 0],⟨areaIndex (0,5,8),true,(157671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,6, false⟩,[208, 305, 5, 309, 10, 2],⟨areaIndex (5,6,8),true,(103137/1000000)⟩⟩, .regular ⟨.polynomial 0,[353, 9, 323],⟨areaIndex (0,2,5),true,(38087/100000)⟩⟩,
   .regular ⟨.polynomial 1,[349, 2, 311],⟨areaIndex (0,4,5),true,(343671/1000000)⟩⟩, .regular ⟨.polynomial 2,[4, 346, 307],⟨areaIndex (0,5,9),true,(585053/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[337, 335, 11],⟨areaIndex (1,4,7),true,(183293/500000)⟩⟩, .regular ⟨.polynomial 51,[314, 11, 4],⟨areaIndex (4,5,6),true,(37667/125000)⟩⟩,
   .regular ⟨.polynomial 52,[315, 11, 311],⟨areaIndex (4,5,7),true,(79559/250000)⟩⟩, .regular ⟨.polynomial 54,[2, 316, 132, 0, 298],⟨areaIndex (4,7,8),true,(33061/250000)⟩⟩,
   .regular ⟨.polynomial 55,[5, 313, 9, 317, 216],⟨areaIndex (0,5,8),true,(157729/1000000)⟩⟩, .regular ⟨.polynomial 56,[3, 314, 318, 11, 217],⟨areaIndex (5,6,8),true,(103141/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(103141/1000000)⟩, ⟨areaIndex (0,5,8),true,(157729/1000000)⟩, ⟨areaIndex (4,7,8),true,(33061/250000)⟩,
   ⟨areaIndex (4,5,7),true,(79559/250000)⟩, ⟨areaIndex (4,5,6),true,(37667/125000)⟩, ⟨areaIndex (1,4,7),true,(183293/500000)⟩,
   ⟨areaIndex (0,5,9),true,(585053/1000000)⟩, ⟨areaIndex (0,4,5),true,(343671/1000000)⟩, ⟨areaIndex (0,2,5),true,(38087/100000)⟩,
   ⟨areaIndex (5,6,8),true,(103137/1000000)⟩, ⟨areaIndex (0,5,8),true,(157671/1000000)⟩, ⟨areaIndex (0,5,7),true,(399053/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 28,[364, 319, 337, 357, 8, 165, 310],⟨areaIndex (2,4,8),true,(201821/1000000)⟩⟩, .regular ⟨.polynomial 58,[22, 315, 334, 177, 336, 80, 292],⟨areaIndex (3,4,7),true,(178947/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[359, 3, 321],⟨areaIndex (0,4,5),true,(343729/1000000)⟩⟩, .regular ⟨.polynomial 62,[322, 19, 3],⟨areaIndex (4,5,6),true,(15067/50000)⟩⟩,
   .regular ⟨.polynomial 44,[323, 6, 319],⟨areaIndex (4,5,7),true,(79561/250000)⟩⟩, .support 63 ⟨areaIndex (0,4,5), areaIndex (4,5,6), areaIndex (0,5,6), (1023/1000)⟩ [2, 232] ⟨areaIndex (0,5,6),true,(195057/1000000)⟩,
   .support 46 ⟨areaIndex (4,5,7), areaIndex (4,5,6), areaIndex (4,6,7), (1023/1000)⟩ [1, 233] ⟨areaIndex (4,6,7),true,(36119/200000)⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[318, 343, 366, 369, 364, 6, 172],⟨areaIndex (4,6,8),true,(26301/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,4,7, true⟩,[309, 327, 74, 143, 13, 3],⟨areaIndex (4,7,8),true,(66123/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,8,9, true⟩,[240, 21, 350, 63, 348, 322, 321],⟨areaIndex (6,8,9),true,(989/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 6,3,5, false⟩,[307, 0, 83, 85, 358, 333, 186],⟨areaIndex (3,5,6),true,(205829/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[307, 9, 344, 346, 343, 0, 7],⟨areaIndex (5,6,7),true,(184351/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(184351/1000000)⟩, ⟨areaIndex (3,5,6),true,(205829/500000)⟩, ⟨areaIndex (6,8,9),true,(989/4000)⟩,
   ⟨areaIndex (4,7,8),true,(66123/500000)⟩, ⟨areaIndex (4,6,8),true,(26301/250000)⟩, ⟨areaIndex (4,6,7),true,(36119/200000)⟩,
   ⟨areaIndex (0,5,6),true,(195057/1000000)⟩, ⟨areaIndex (4,5,7),true,(79561/250000)⟩, ⟨areaIndex (4,5,6),true,(15067/50000)⟩,
   ⟨areaIndex (0,4,5),true,(343729/1000000)⟩, ⟨areaIndex (3,4,7),true,(178947/1000000)⟩, ⟨areaIndex (2,4,8),true,(201821/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[305, 103, 341, 345, 20, 9, 18],⟨areaIndex (0,5,7),true,(99891/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[231, 328, 4, 332, 10, 0],⟨areaIndex (0,5,8),true,(3157/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,6, false⟩,[232, 329, 5, 333, 10, 2],⟨areaIndex (5,6,8),true,(12893/125000)⟩⟩, .regular ⟨.polynomial 0,[377, 9, 347],⟨areaIndex (0,2,5),true,(381057/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[373, 2, 335],⟨areaIndex (0,4,5),true,(6877/20000)⟩⟩, .regular ⟨.polynomial 2,[4, 370, 331],⟨areaIndex (0,5,9),true,(146391/250000)⟩⟩,
   .regular ⟨.polynomial 50,[361, 359, 11],⟨areaIndex (1,4,7),true,(73319/200000)⟩⟩, .regular ⟨.polynomial 51,[338, 11, 4],⟨areaIndex (4,5,6),true,(75337/250000)⟩⟩,
   .regular ⟨.polynomial 52,[339, 11, 335],⟨areaIndex (4,5,7),true,(159123/500000)⟩⟩, .regular ⟨.polynomial 54,[2, 340, 156, 0, 322],⟨areaIndex (4,7,8),true,(16531/125000)⟩⟩,
   .regular ⟨.polynomial 55,[5, 337, 9, 341, 240],⟨areaIndex (0,5,8),true,(39469/250000)⟩⟩, .regular ⟨.polynomial 56,[3, 338, 342, 11, 241],⟨areaIndex (5,6,8),true,(51573/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(51573/500000)⟩, ⟨areaIndex (0,5,8),true,(39469/250000)⟩, ⟨areaIndex (4,7,8),true,(16531/125000)⟩,
   ⟨areaIndex (4,5,7),true,(159123/500000)⟩, ⟨areaIndex (4,5,6),true,(75337/250000)⟩, ⟨areaIndex (1,4,7),true,(73319/200000)⟩,
   ⟨areaIndex (0,5,9),true,(146391/250000)⟩, ⟨areaIndex (0,4,5),true,(6877/20000)⟩, ⟨areaIndex (0,2,5),true,(381057/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(12893/125000)⟩, ⟨areaIndex (0,5,8),true,(3157/20000)⟩, ⟨areaIndex (0,5,7),true,(99891/250000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 28,[388, 343, 361, 381, 8, 189, 334],⟨areaIndex (2,4,8),true,(100921/500000)⟩⟩, .regular ⟨.polynomial 33,[382, 2, 344],⟨areaIndex (0,4,5),true,(85969/250000)⟩⟩,
   .regular ⟨.polynomial 62,[345, 18, 2],⟨areaIndex (4,5,6),true,(6027/20000)⟩⟩, .regular ⟨.polynomial 44,[346, 5, 342],⟨areaIndex (4,5,7),true,(39781/125000)⟩⟩,
   .support 63 ⟨areaIndex (0,4,5), areaIndex (4,5,6), areaIndex (0,5,6), (1023/1000)⟩ [2, 255] ⟨areaIndex (0,5,6),true,(9757/50000)⟩, .support 46 ⟨areaIndex (4,5,7), areaIndex (4,5,6), areaIndex (4,6,7), (1023/1000)⟩ [1, 256] ⟨areaIndex (4,6,7),true,(180597/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[341, 366, 389, 392, 387, 5, 195],⟨areaIndex (4,6,8),true,(52603/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,8,9, true⟩,[262, 19, 372, 85, 370, 344, 343],⟨areaIndex (6,8,9),true,(30907/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 6,3,5, false⟩,[329, 0, 105, 107, 380, 355, 208],⟨areaIndex (3,5,6),true,(25729/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[329, 31, 366, 368, 365, 0, 6],⟨areaIndex (5,6,7),true,(92177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[327, 125, 363, 367, 18, 8, 16],⟨areaIndex (0,5,7),true,(399791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[253, 350, 13, 354, 9, 0],⟨areaIndex (0,5,8),true,(15793/100000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(15793/100000)⟩, ⟨areaIndex (0,5,7),true,(399791/1000000)⟩, ⟨areaIndex (5,6,7),true,(92177/500000)⟩,
   ⟨areaIndex (3,5,6),true,(25729/62500)⟩, ⟨areaIndex (6,8,9),true,(30907/125000)⟩, ⟨areaIndex (4,6,8),true,(52603/500000)⟩,
   ⟨areaIndex (4,6,7),true,(180597/1000000)⟩, ⟨areaIndex (0,5,6),true,(9757/50000)⟩, ⟨areaIndex (4,5,7),true,(39781/125000)⟩,
   ⟨areaIndex (4,5,6),true,(6027/20000)⟩, ⟨areaIndex (0,4,5),true,(85969/250000)⟩, ⟨areaIndex (2,4,8),true,(100921/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,5,6, false⟩,[254, 351, 14, 355, 9, 2],⟨areaIndex (5,6,8),true,(103147/1000000)⟩⟩, .regular ⟨.polynomial 0,[399, 8, 369],⟨areaIndex (0,2,5),true,(19057/50000)⟩⟩,
   .regular ⟨.polynomial 1,[395, 2, 357],⟨areaIndex (0,4,5),true,(34393/100000)⟩⟩, .regular ⟨.polynomial 2,[4, 392, 353],⟨areaIndex (0,5,9),true,(585791/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[383, 381, 10],⟨areaIndex (1,4,7),true,(366597/1000000)⟩⟩, .regular ⟨.polynomial 51,[360, 10, 4],⟨areaIndex (4,5,6),true,(301353/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[1, 361, 177, 14, 343],⟨areaIndex (4,7,8),true,(132249/1000000)⟩⟩, .regular ⟨.polynomial 55,[4, 358, 8, 362, 261],⟨areaIndex (0,5,8),true,(157941/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[408, 363, 381, 401, 6, 209, 354],⟨areaIndex (2,4,8),true,(201851/1000000)⟩⟩, .regular ⟨.polynomial 33,[402, 1, 364],⟨areaIndex (0,4,5),true,(343941/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[365, 3, 361],⟨areaIndex (4,5,7),true,(318249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[358, 383, 406, 409, 404, 2, 212],⟨areaIndex (4,6,8),true,(105207/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(105207/1000000)⟩, ⟨areaIndex (4,5,7),true,(318249/1000000)⟩, ⟨areaIndex (0,4,5),true,(343941/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(201851/1000000)⟩, ⟨areaIndex (0,5,8),true,(157941/1000000)⟩, ⟨areaIndex (4,7,8),true,(132249/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(301353/1000000)⟩, ⟨areaIndex (1,4,7),true,(366597/1000000)⟩, ⟨areaIndex (0,5,9),true,(585791/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(34393/100000)⟩, ⟨areaIndex (0,2,5),true,(19057/50000)⟩, ⟨areaIndex (5,6,8),true,(103147/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 6,8,9, true⟩,[279, 14, 389, 102, 387, 361, 360],⟨areaIndex (6,8,9),true,(247259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 6,3,5, false⟩,[346, 0, 122, 124, 397, 372, 225],⟨areaIndex (3,5,6),true,(102917/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[346, 48, 383, 385, 382, 0, 8],⟨areaIndex (5,6,7),true,(36871/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[344, 142, 380, 384, 13, 5, 11],⟨areaIndex (0,5,7),true,(99973/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[270, 367, 9, 371, 6, 0],⟨areaIndex (0,5,8),true,(31593/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,6, false⟩,[271, 368, 10, 372, 11, 2],⟨areaIndex (5,6,8),true,(25787/250000)⟩⟩,
   .regular ⟨.polynomial 1,[411, 1, 373],⟨areaIndex (0,4,5),true,(68793/200000)⟩⟩, .regular ⟨.polynomial 2,[3, 408, 369],⟨areaIndex (0,5,9),true,(146473/250000)⟩⟩,
   .regular ⟨.polynomial 51,[375, 8, 2],⟨areaIndex (4,5,6),true,(60271/200000)⟩⟩, .regular ⟨.polynomial 55,[2, 372, 5, 376, 275],⟨areaIndex (0,5,8),true,(15797/100000)⟩⟩,
   .regular ⟨.polynomial 33,[415, 0, 377],⟨areaIndex (0,4,5),true,(34397/100000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(34397/100000)⟩, ⟨areaIndex (0,5,8),true,(15797/100000)⟩, ⟨areaIndex (4,5,6),true,(60271/200000)⟩,
   ⟨areaIndex (0,5,9),true,(146473/250000)⟩, ⟨areaIndex (0,4,5),true,(68793/200000)⟩, ⟨areaIndex (5,6,8),true,(25787/250000)⟩,
   ⟨areaIndex (0,5,8),true,(31593/200000)⟩, ⟨areaIndex (0,5,7),true,(99973/250000)⟩, ⟨areaIndex (5,6,7),true,(36871/200000)⟩,
   ⟨areaIndex (3,5,6),true,(102917/250000)⟩, ⟨areaIndex (6,8,9),true,(247259/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,4,5),true,(34397/100000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(146473/250000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(215001/1000000)⟩, ⟨areaIndex (1,8,9),true,(347/500)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(7693/25000)⟩,
   ⟨areaIndex (4,5,6),true,(60271/200000)⟩, ⟨areaIndex (4,5,7),true,(318249/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(25573/62500)⟩, ⟨areaIndex (4,6,9),true,(184781/500000)⟩]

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
  have hsub : exported.all (state28.contains) = true := by decide +kernel
  intro e he
  exact hb29 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmllpmmStage1
