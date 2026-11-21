module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLLmpmmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllmpmmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(379167/1000000)), ((21139/200000),(201211/500000)), ((347/500),(881577/1000000)), ((736291/1000000),(907/1000)), ((347/500),(881577/1000000)), ((736291/1000000),(1)), ((136911/1000000),(565281/1000000)), ((148497/1000000),(584541/1000000)), ((17583/40000),(788577/1000000)), ((234629/1000000),(117717/200000)), ((13893/100000),(679461/2000000)), ((12857/20000),(894087/1000000)), ((418487/500000),(1)), ((119863/1000000),(503731/1000000))]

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
   Bracket.fact (0,6,9) true, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (3,5,6) true,
   Bracket.fact (3,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (5,6,9) true, Bracket.fact (6,8,9) false,
   Bracket.fact (0,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (2,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (5,6,7) true, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(401149209/500000000)⟩, ⟨areaIndex (3,4,9),false,(12801267/50000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,9),false,(120431961/500000000)⟩, ⟨areaIndex (2,3,5),false,(467729/500000)⟩, ⟨areaIndex (1,8,9),false,(79560282773/100000000000)⟩,
   ⟨areaIndex (1,5,9),false,(189509369609/200000000000)⟩, ⟨areaIndex (1,5,8),false,(65707205093/200000000000)⟩, ⟨areaIndex (1,5,7),false,(29803699663/40000000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,8,9),false,(48389/62500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(122244939357/250000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(844492432641/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(53661786751/125000000000)⟩,
   ⟨areaIndex (0,1,8),false,(704571774899/2000000000000)⟩, ⟨areaIndex (0,1,7),false,(76655357151/200000000000)⟩, ⟨areaIndex (0,1,4),false,(116820352777/200000000000)⟩,
   ⟨areaIndex (0,1,3),false,(295789305763/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(279/1000)⟩,
   ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(708539/2000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(915115088849/2000000000000)⟩,
   ⟨areaIndex (2,3,5),true,(736291/1000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(1450535083/4000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(736291/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(145789/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(1569827823/10000000000)⟩,
   ⟨areaIndex (0,4,9),true,(199121292801/500000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(89281/250000)⟩, ⟨areaIndex (0,3,4),true,(155507567359/1000000000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(279/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (401149209/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (12801267/50000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (120431961/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (79560282773/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (189509369609/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (65707205093/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (29803699663/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (48389/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (122244939357/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (844492432641/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (53661786751/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (704571774899/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (76655357151/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (116820352777/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (295789305763/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,8) true true
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (708539/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (915115088849/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (736291/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (1450535083/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (736291/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (32596883/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (145789/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (1569827823/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (199121292801/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (89281/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (155507567359/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,1,4) 6

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,1,9) 6

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,2,9) 6

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (0,5,9) 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (1,4,5) 6

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨0,2,4,6,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨0,2,5,6,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨1,0,3,5,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨1,0,3,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨1,3,4,5,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨1,4,5,6,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,1,4,7,8⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨5,1,4,8,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 2 1 3 4 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 6 1 2 4 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 0 6 2 3 5 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 4 0 2 6 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 1 4 0 2 6 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 1 6 0 5 7 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 1 7 0 2 3 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 5 0 3 4 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 3 5 2 4 8 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 4 7 2 3 5 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 5 8 0 1 3 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 5 8 0 2 3 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 6 7 0 1 3 5

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 6 7 0 2 3 4

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 7 8 0 2 3 5

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 7 9 1 4 5 6

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,1,4,6)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,2,5,6)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,2,6,7)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (0,2,6,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,3,7,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,5,7,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,7,8,9)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (1,2,3,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,2,4,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,5,8,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (2,4,6,7)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (3,5,7,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (5,6,7,9)

def clause48 : Clause := [(relation48.index facts false).getD []]

def terms49 : SignedPoly := [((1),[(0,1,4),(0,1,7)]), ((-1023/1000),[(0,1,4)]), ((-1023/1000),[(0,4,7)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 4) (c := 3) (d := 7) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms50 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((1),[(3,7,9),(3,4,9)]), ((-20164/15625),[(3,7,9)]), ((20164/15625),[(4,7,9)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 3) (b := 4)
        (c := 5) (d := 7) (e := 9) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 7) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 7) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms52 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,6,7)]), ((-1),[(3,6,7)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 0 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms53 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,6,7)]), ((-1),[(4,6,7)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 0 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation54 : Relation := .fan (0,2,5) 6

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (0,3,9) 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (0,4,9) 7

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (0,8,9) 7

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (1,2,4) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (1,3,9) 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .fan (2,4,8) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (3,5,7) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (3,6,9) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (4,5,7) 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨0,2,3,6,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨0,2,6,8,9⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨2,0,3,5,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨6,0,2,5,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨7,0,1,2,3⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 0 2 1 3 4 9

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 2 4 0 3 6 7

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 4 6 0 1 3 7

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 4 7 2 3 6 9

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 4 8 2 3 5 9

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (0,2,3,9)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (0,4,5,8)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (0,4,7,9)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (1,4,7,9)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .affine (3,5,8,9)

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 0 2 1 3 4 6

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 4 7 0 2 3 9

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (1,3,6,9)

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .affine (3,5,7,9)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨7,0,1,2,4⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨7,0,1,3,9⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .fan (2,3,6) 7

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨6,0,2,3,9⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨7,0,2,3,4⟩

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .affine (0,1,3,6)

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .six 0 2 1 3 6 9

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .affine (0,1,6,9)

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .affine (1,3,7,9)

def clause95 : Clause := [(relation95.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   clause52_holds S hs,
   clause53_holds S hs,
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[24, 83, 58],⟨areaIndex (0,3,6),false,(405579/1000000)⟩⟩, .regular ⟨.polynomial 1,[24, 84, 54],⟨areaIndex (0,4,6),false,(199051/500000)⟩⟩,
   .regular ⟨.polynomial 2,[22, 85, 67],⟨areaIndex (1,6,9),false,(48659/200000)⟩⟩, .regular ⟨.polynomial 3,[20, 80, 68],⟨areaIndex (2,6,9),false,(15149/50000)⟩⟩,
   .regular ⟨.polynomial 4,[72, 68, 32],⟨areaIndex (0,5,9),true,(171491/500000)⟩⟩, .regular ⟨.polynomial 5,[14, 58, 57],⟨areaIndex (4,5,6),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[86, 76, 81, 79, 24],⟨areaIndex (0,3,8),true,(61213/500000)⟩⟩, .regular ⟨.polynomial 7,[86, 72, 84, 76, 24],⟨areaIndex (0,4,6),true,(41547/200000)⟩⟩,
   .regular ⟨.polynomial 8,[86, 73, 85, 3, 25],⟨areaIndex (0,5,6),true,(23659/200000)⟩⟩, .regular ⟨.polynomial 9,[93, 66, 91, 68, 17],⟨areaIndex (0,1,3),true,(17957/62500)⟩⟩,
   .regular ⟨.polynomial 9,[94, 67, 92, 69, 34],⟨areaIndex (1,5,7),true,(361869/1000000)⟩⟩, .regular ⟨.polynomial 10,[93, 67, 92, 68, 35],⟨areaIndex (1,7,8),true,(37129/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(37129/200000)⟩, ⟨areaIndex (1,5,7),true,(361869/1000000)⟩, ⟨areaIndex (0,1,3),true,(17957/62500)⟩,
   ⟨areaIndex (0,5,6),true,(23659/200000)⟩, ⟨areaIndex (0,4,6),true,(41547/200000)⟩, ⟨areaIndex (0,3,8),true,(61213/500000)⟩,
   ⟨areaIndex (4,5,6),false,(695577/1000000)⟩, ⟨areaIndex (0,5,9),true,(171491/500000)⟩, ⟨areaIndex (2,6,9),false,(15149/50000)⟩,
   ⟨areaIndex (1,6,9),false,(48659/200000)⟩, ⟨areaIndex (0,4,6),false,(199051/500000)⟩, ⟨areaIndex (0,3,6),false,(405579/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[72, 63, 67, 66, 22],⟨areaIndex (1,4,9),true,(154891/500000)⟩⟩, .regular ⟨.polynomial 12,[66, 64, 0, 65, 22],⟨areaIndex (1,6,9),true,(105891/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[94, 59, 90, 63, 32],⟨areaIndex (2,3,7),true,(11069/100000)⟩⟩, .regular ⟨.polynomial 14,[94, 61, 89, 64, 34],⟨areaIndex (2,4,9),true,(115551/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[75, 43, 67, 50, 16],⟨areaIndex (1,5,8),true,(82897/500000)⟩⟩, .regular ⟨.polynomial 15,[76, 44, 68, 51, 24],⟨areaIndex (3,5,9),true,(202439/500000)⟩⟩,
   .regular ⟨.polynomial 16,[72, 47, 7, 48, 25],⟨areaIndex (4,5,7),true,(298889/1000000)⟩⟩, .regular ⟨.polynomial 17,[73, 46, 70, 49, 26],⟨areaIndex (4,5,9),true,(196453/500000)⟩⟩,
   .regular ⟨.polynomial 18,[68, 47, 62, 54, 20],⟨areaIndex (2,5,8),true,(117689/1000000)⟩⟩, .regular ⟨.polynomial 19,[77, 50, 9, 55, 28],⟨areaIndex (3,7,8),true,(155203/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[82, 98, 59, 107, 79, 101, 41],⟨areaIndex (1,4,7),true,(70257/500000)⟩⟩, .regular ⟨.polynomial 21,[86, 89, 68, 106, 0, 100, 21],⟨areaIndex (1,2,7),true,(24533/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(24533/200000)⟩, ⟨areaIndex (1,4,7),true,(70257/500000)⟩, ⟨areaIndex (3,7,8),true,(155203/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(117689/1000000)⟩, ⟨areaIndex (4,5,9),true,(196453/500000)⟩, ⟨areaIndex (4,5,7),true,(298889/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(202439/500000)⟩, ⟨areaIndex (1,5,8),true,(82897/500000)⟩, ⟨areaIndex (2,4,9),true,(115551/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(11069/100000)⟩, ⟨areaIndex (1,6,9),true,(105891/1000000)⟩, ⟨areaIndex (1,4,9),true,(154891/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[72, 89, 6, 101, 70, 15, 23],⟨areaIndex (2,5,9),true,(288797/1000000)⟩⟩, .regular ⟨.polynomial 23,[102, 2, 91, 88, 101, 78, 48],⟨areaIndex (2,6,7),true,(113219/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[103, 13, 91, 89, 100, 79, 49],⟨areaIndex (2,6,9),true,(140169/1000000)⟩⟩, .regular ⟨.polynomial 25,[55, 110, 91, 79, 22, 77, 24],⟨areaIndex (0,5,7),true,(50551/250000)⟩⟩,
   .regular ⟨.polynomial 26,[75, 110, 21, 4, 103, 85, 47],⟨areaIndex (1,7,8),true,(199673/1000000)⟩⟩, .regular ⟨.polynomial 27,[102, 8, 65, 107, 99, 77, 31],⟨areaIndex (0,3,8),true,(25573/200000)⟩⟩,
   .regular ⟨.polynomial 28,[74, 12, 69, 68, 14, 64, 34],⟨areaIndex (4,8,9),true,(192557/1000000)⟩⟩, .regular ⟨.polynomial 29,[13, 76, 6, 68, 77, 12, 35],⟨areaIndex (4,7,9),true,(98677/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[22, 61, 89, 99, 114, 66, 39],⟨areaIndex (0,3,7),true,(93317/500000)⟩⟩, .regular ⟨.polynomial 31,[113, 60, 79, 100, 107, 67, 48],⟨areaIndex (2,5,8),true,(125947/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[93, 100, 106, 84, 118, 67, 58],⟨areaIndex (5,6,7),true,(11657/62500)⟩⟩, .regular ⟨.polynomial 33,[84, 101, 108, 9, 114, 68, 54],⟨areaIndex (4,6,7),true,(27579/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(27579/250000)⟩, ⟨areaIndex (5,6,7),true,(11657/62500)⟩, ⟨areaIndex (2,5,8),true,(125947/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93317/500000)⟩, ⟨areaIndex (4,7,9),true,(98677/1000000)⟩, ⟨areaIndex (4,8,9),true,(192557/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(25573/200000)⟩, ⟨areaIndex (1,7,8),true,(199673/1000000)⟩, ⟨areaIndex (0,5,7),true,(50551/250000)⟩,
   ⟨areaIndex (2,6,9),true,(140169/1000000)⟩, ⟨areaIndex (2,6,7),true,(113219/1000000)⟩, ⟨areaIndex (2,5,9),true,(288797/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[116, 65, 108, 77, 114, 14, 40],⟨areaIndex (0,7,8),true,(37697/250000)⟩⟩, .regular ⟨.polynomial 35,[91, 63, 89, 5, 90, 65, 31],⟨areaIndex (1,7,9),true,(7401/62500)⟩⟩,
   .regular ⟨.polynomial 36,[121, 30, 91],⟨areaIndex (0,1,4),true,(78747/200000)⟩⟩, .regular ⟨.polynomial 37,[116, 30, 82],⟨areaIndex (0,2,5),true,(60859/200000)⟩⟩,
   .regular ⟨.polynomial 38,[117, 106, 14],⟨areaIndex (0,2,7),true,(299219/1000000)⟩⟩, .regular ⟨.polynomial 39,[118, 106, 14],⟨areaIndex (0,2,9),true,(326169/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 106, 73],⟨areaIndex (0,3,9),true,(186317/500000)⟩⟩, .regular ⟨.polynomial 41,[15, 107, 71],⟨areaIndex (0,5,9),true,(97051/250000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 108, 69],⟨areaIndex (0,8,9),true,(84197/250000)⟩⟩, .regular ⟨.polynomial 43,[21, 102, 30],⟨areaIndex (1,2,3),true,(65271/200000)⟩⟩,
   .regular ⟨.polynomial 44,[22, 23, 91],⟨areaIndex (1,2,4),true,(356179/1000000)⟩⟩, .regular ⟨.polynomial 45,[54, 98, 74],⟨areaIndex (1,8,9),true,(458463/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(458463/1000000)⟩, ⟨areaIndex (1,2,4),true,(356179/1000000)⟩, ⟨areaIndex (1,2,3),true,(65271/200000)⟩,
   ⟨areaIndex (0,8,9),true,(84197/250000)⟩, ⟨areaIndex (0,5,9),true,(97051/250000)⟩, ⟨areaIndex (0,3,9),true,(186317/500000)⟩,
   ⟨areaIndex (0,2,9),true,(326169/1000000)⟩, ⟨areaIndex (0,2,7),true,(299219/1000000)⟩, ⟨areaIndex (0,2,5),true,(60859/200000)⟩,
   ⟨areaIndex (0,1,4),true,(78747/200000)⟩, ⟨areaIndex (1,7,9),true,(7401/62500)⟩, ⟨areaIndex (0,7,8),true,(37697/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[93, 22, 12],⟨areaIndex (2,4,6),true,(63307/200000)⟩⟩, .regular ⟨.polynomial 47,[83, 27, 78],⟨areaIndex (3,5,7),true,(341203/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[15, 78, 76],⟨areaIndex (5,6,9),true,(11641/31250)⟩⟩, .support 49 ⟨areaIndex (0,1,4), areaIndex (0,1,7), areaIndex (0,4,7), (1023/1000)⟩ [12, 73] ⟨areaIndex (0,4,7),true,(123109/500000)⟩,
   .regular ⟨.polynomial 50,[90],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[75, 103, 119, 136, 11, 114, 93],⟨areaIndex (2,6,9),true,(149577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,3,4, false⟩,[76, 104, 120, 137, 127, 114, 91],⟨areaIndex (3,4,6),true,(31287/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,5,8, true⟩,[77, 105, 121, 138, 122, 38, 84],⟨areaIndex (5,6,8),true,(110663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,4,5, false⟩,[76, 42, 121, 139, 127, 110, 36],⟨areaIndex (4,5,6),true,(393579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[75, 102, 5, 16, 76, 130],⟨areaIndex (0,3,7),false,(51999/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,1,2, false⟩,[76, 103, 6, 17, 143, 11],⟨areaIndex (1,2,7),true,(65351/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[77, 104, 7, 18, 139, 108],⟨areaIndex (2,3,7),true,(56703/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(56703/500000)⟩, ⟨areaIndex (1,2,7),true,(65351/500000)⟩, ⟨areaIndex (0,3,7),false,(51999/125000)⟩,
   ⟨areaIndex (4,5,6),true,(393579/1000000)⟩, ⟨areaIndex (5,6,8),true,(110663/1000000)⟩, ⟨areaIndex (3,4,6),true,(31287/250000)⟩,
   ⟨areaIndex (2,6,9),true,(149577/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,4,7),true,(123109/500000)⟩,
   ⟨areaIndex (5,6,9),true,(11641/31250)⟩, ⟨areaIndex (3,5,7),true,(341203/1000000)⟩, ⟨areaIndex (2,4,6),true,(63307/200000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,5, true⟩,[78, 105, 8, 19, 76, 7, 98],⟨areaIndex (3,5,7),false,(564753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,3, true⟩,[78, 7, 126, 138, 141, 18],⟨areaIndex (0,3,6),true,(40573/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[79, 8, 127, 139, 22, 18],⟨areaIndex (0,5,6),true,(131707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,2,3, true⟩,[80, 9, 128, 140, 82, 109],⟨areaIndex (2,3,6),false,(252787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[81, 10, 129, 141, 82, 48],⟨areaIndex (2,4,6),false,(524263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,3,9, false⟩,[82, 11, 130, 142, 80, 68],⟨areaIndex (3,6,9),false,(266767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,4,8, false⟩,[83, 12, 131, 143, 136, 110, 35],⟨areaIndex (4,6,8),true,(80813/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[79, 92, 131, 30, 140, 103, 102],⟨areaIndex (3,4,7),true,(25127/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[79, 8, 125, 9, 121, 19, 13],⟨areaIndex (4,6,7),true,(129009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[78, 12, 121, 122, 126, 1, 19],⟨areaIndex (3,6,7),true,(4799/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,1, true⟩,[75, 95, 32, 41, 91, 90],⟨areaIndex (0,1,7),false,(91913/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[76, 96, 33, 42, 131, 107, 106],⟨areaIndex (3,4,7),true,(5059/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(5059/50000)⟩, ⟨areaIndex (0,1,7),false,(91913/250000)⟩, ⟨areaIndex (3,6,7),true,(4799/40000)⟩,
   ⟨areaIndex (4,6,7),true,(129009/1000000)⟩, ⟨areaIndex (3,4,7),true,(25127/250000)⟩, ⟨areaIndex (4,6,8),true,(80813/500000)⟩,
   ⟨areaIndex (3,6,9),false,(266767/500000)⟩, ⟨areaIndex (2,4,6),false,(524263/1000000)⟩, ⟨areaIndex (2,3,6),false,(252787/500000)⟩,
   ⟨areaIndex (0,5,6),true,(131707/1000000)⟩, ⟨areaIndex (0,3,6),true,(40573/200000)⟩, ⟨areaIndex (3,5,7),false,(564753/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[19, 106, 38, 119, 30, 87, 85],⟨areaIndex (0,8,9),false,(371767/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[20, 107, 39, 120, 20],⟨areaIndex (2,3,8),false,(688053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,3, true⟩,[10, 4, 48, 14, 154, 12],⟨areaIndex (0,3,7),true,(105097/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,4, true⟩,[11, 5, 49, 15, 154, 148, 67],⟨areaIndex (0,4,7),true,(295009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,2,3, true⟩,[12, 6, 50, 16, 12],⟨areaIndex (2,3,7),false,(13619/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[13, 7, 51, 17, 121, 113, 10],⟨areaIndex (4,7,8),true,(85197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[4, 56, 119, 18, 126, 44],⟨areaIndex (2,5,7),true,(60139/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[14, 10, 53, 124, 125, 114, 111],⟨areaIndex (3,7,9),true,(62997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[19, 109, 58, 114, 160, 40, 39],⟨areaIndex (0,2,8),true,(45703/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[20, 110, 59, 115, 19, 18, 147],⟨areaIndex (0,6,8),true,(121729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, true⟩,[21, 111, 60, 116, 29, 5],⟨areaIndex (2,3,8),false,(40821/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[22, 112, 61, 117, 131, 4],⟨areaIndex (2,5,8),true,(70527/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(70527/500000)⟩, ⟨areaIndex (2,3,8),false,(40821/62500)⟩, ⟨areaIndex (0,6,8),true,(121729/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(45703/125000)⟩, ⟨areaIndex (3,7,9),true,(62997/500000)⟩, ⟨areaIndex (2,5,7),true,(60139/500000)⟩,
   ⟨areaIndex (4,7,8),true,(85197/500000)⟩, ⟨areaIndex (2,3,7),false,(13619/50000)⟩, ⟨areaIndex (0,4,7),true,(295009/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(105097/500000)⟩, ⟨areaIndex (2,3,8),false,(688053/1000000)⟩, ⟨areaIndex (0,8,9),false,(371767/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,6,9), 7,0,5, true⟩,[18, 110, 4, 14, 156, 21, 40],⟨areaIndex (0,5,7),true,(228677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[19, 111, 5, 15, 55, 3, 40],⟨areaIndex (0,7,8),true,(85579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,1,2, false⟩,[20, 112, 6, 16, 40, 148, 147],⟨areaIndex (1,2,7),true,(5347/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[81, 31, 20, 117, 15, 37, 17],⟨areaIndex (3,7,8),true,(31893/200000)⟩⟩,
   .support 51 ⟨areaIndex (3,7,9), areaIndex (3,4,9), areaIndex (4,7,9), (20164/15625)⟩ [8, 89] ⟨areaIndex (4,7,9),true,(100997/1000000)⟩, .regular ⟨.polynomial 52,[155, 19],⟨areaIndex (0,2,3),true,(28793/40000)⟩⟩,
   .regular ⟨.polynomial 53,[156, 21],⟨areaIndex (0,2,4),true,(728859/1000000)⟩⟩, .regular ⟨.polynomial 54,[168, 28, 134],⟨areaIndex (0,2,5),true,(317707/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[169, 157, 38],⟨areaIndex (0,2,9),true,(335577/1000000)⟩⟩, .regular ⟨.polynomial 55,[18, 157, 13],⟨areaIndex (0,3,9),true,(107297/250000)⟩⟩,
   .regular ⟨.polynomial 56,[18, 158, 5],⟨areaIndex (0,4,9),true,(244503/500000)⟩⟩, .regular ⟨.polynomial 4,[10, 159, 123],⟨areaIndex (0,5,9),true,(414677/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(414677/1000000)⟩, ⟨areaIndex (0,4,9),true,(244503/500000)⟩, ⟨areaIndex (0,3,9),true,(107297/250000)⟩,
   ⟨areaIndex (0,2,9),true,(335577/1000000)⟩, ⟨areaIndex (0,2,5),true,(317707/1000000)⟩, ⟨areaIndex (0,2,4),true,(728859/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(28793/40000)⟩, ⟨areaIndex (4,7,9),true,(100997/1000000)⟩, ⟨areaIndex (3,7,8),true,(31893/200000)⟩,
   ⟨areaIndex (1,2,7),true,(5347/40000)⟩, ⟨areaIndex (0,7,8),true,(85579/500000)⟩, ⟨areaIndex (0,5,7),true,(228677/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 57,[10, 160, 121],⟨areaIndex (0,8,9),true,(178579/500000)⟩⟩, .regular ⟨.polynomial 58,[10, 74, 142],⟨areaIndex (1,2,4),true,(367189/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[155, 60, 18],⟨areaIndex (1,3,9),true,(33741/100000)⟩⟩, .regular ⟨.polynomial 60,[144, 140, 21],⟨areaIndex (2,4,8),true,(178197/500000)⟩⟩,
   .regular ⟨.polynomial 61,[134, 12, 129],⟨areaIndex (3,5,7),true,(69093/200000)⟩⟩, .regular ⟨.polynomial 62,[31, 21, 127],⟨areaIndex (3,6,9),true,(338969/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[132, 24, 131],⟨areaIndex (4,5,7),true,(178197/500000)⟩⟩, .regular ⟨.polynomial 6,[13, 173, 22, 176, 121],⟨areaIndex (0,3,8),true,(140431/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[14, 169, 181, 10, 121],⟨areaIndex (0,3,6),true,(54633/250000)⟩⟩, .regular ⟨.polynomial 7,[14, 170, 182, 10, 122],⟨areaIndex (0,4,6),true,(57907/250000)⟩⟩,
   .regular ⟨.polynomial 65,[183, 9, 25, 171, 123],⟨areaIndex (0,6,8),true,(137467/1000000)⟩⟩, .regular ⟨.polynomial 13,[17, 152, 66, 156, 125],⟨areaIndex (2,3,7),true,(11613/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(11613/100000)⟩, ⟨areaIndex (0,6,8),true,(137467/1000000)⟩, ⟨areaIndex (0,4,6),true,(57907/250000)⟩,
   ⟨areaIndex (0,3,6),true,(54633/250000)⟩, ⟨areaIndex (0,3,8),true,(140431/1000000)⟩, ⟨areaIndex (4,5,7),true,(178197/500000)⟩,
   ⟨areaIndex (3,6,9),true,(338969/1000000)⟩, ⟨areaIndex (3,5,7),true,(69093/200000)⟩, ⟨areaIndex (2,4,8),true,(178197/500000)⟩,
   ⟨areaIndex (1,3,9),true,(33741/100000)⟩, ⟨areaIndex (1,2,4),true,(367189/1000000)⟩, ⟨areaIndex (0,8,9),true,(178579/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 14,[17, 154, 15, 157, 127],⟨areaIndex (2,4,9),true,(127323/1000000)⟩⟩, .regular ⟨.polynomial 66,[17, 155, 16, 157, 128],⟨areaIndex (2,5,9),true,(20473/62500)⟩⟩,
   .regular ⟨.polynomial 67,[158, 151, 2, 26, 27],⟨areaIndex (2,5,7),true,(406/3125)⟩⟩, .regular ⟨.polynomial 68,[183, 140, 26, 145, 50],⟨areaIndex (0,5,8),true,(48233/500000)⟩⟩,
   .regular ⟨.polynomial 69,[160, 141, 1, 146, 51],⟨areaIndex (2,5,8),true,(71321/500000)⟩⟩, .regular ⟨.polynomial 70,[190, 62, 178, 156, 109],⟨areaIndex (0,5,6),true,(142889/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[196, 6, 73, 171, 56],⟨areaIndex (1,2,7),true,(7239/50000)⟩⟩, .regular ⟨.polynomial 72,[171, 142, 67, 149, 122],⟨areaIndex (3,8,9),true,(232431/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[176, 75, 44, 201, 173, 25, 135],⟨areaIndex (1,4,7),true,(37289/250000)⟩⟩, .regular ⟨.polynomial 73,[177, 24, 152, 202, 18, 26, 136],⟨areaIndex (1,4,9),true,(45777/125000)⟩⟩,
   .regular ⟨.polynomial 23,[195, 1, 184, 20, 77, 171, 141],⟨areaIndex (2,6,7),true,(129853/1000000)⟩⟩, .regular ⟨.polynomial 24,[196, 1, 184, 21, 26, 172, 142],⟨areaIndex (2,6,9),true,(85101/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(85101/500000)⟩, ⟨areaIndex (2,6,7),true,(129853/1000000)⟩, ⟨areaIndex (1,4,9),true,(45777/125000)⟩,
   ⟨areaIndex (1,4,7),true,(37289/250000)⟩, ⟨areaIndex (3,8,9),true,(232431/1000000)⟩, ⟨areaIndex (1,2,7),true,(7239/50000)⟩,
   ⟨areaIndex (0,5,6),true,(142889/1000000)⟩, ⟨areaIndex (2,5,8),true,(71321/500000)⟩, ⟨areaIndex (0,5,8),true,(48233/500000)⟩,
   ⟨areaIndex (2,5,7),true,(406/3125)⟩, ⟨areaIndex (2,5,9),true,(20473/62500)⟩, ⟨areaIndex (2,4,9),true,(127323/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 25,[148, 203, 184, 172, 24, 170, 117],⟨areaIndex (0,5,7),true,(229609/1000000)⟩⟩, .regular ⟨.polynomial 26,[168, 203, 17, 6, 40, 178, 140],⟨areaIndex (1,7,8),true,(107753/500000)⟩⟩,
   .regular ⟨.polynomial 74,[17, 167, 52, 31, 188, 171, 57],⟨areaIndex (0,3,7),true,(28321/125000)⟩⟩, .regular ⟨.polynomial 75,[180, 17, 0, 176, 205, 68, 147],⟨areaIndex (4,6,7),true,(131053/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[22, 169, 4, 52, 170, 0, 60],⟨areaIndex (4,7,9),true,(60261/500000)⟩⟩, .regular ⟨.polynomial 77,[107, 25, 15, 161, 171, 155, 72],⟨areaIndex (4,8,9),true,(101107/500000)⟩⟩,
   .regular ⟨.polynomial 33,[175, 192, 199, 7, 35, 56, 145],⟨areaIndex (4,6,7),true,(281/2000)⟩⟩, .regular ⟨.polynomial 35,[181, 153, 179, 2, 180, 155, 121],⟨areaIndex (1,7,9),true,(121337/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[147, 35, 131],⟨areaIndex (0,3,9),false,(37489/50000)⟩⟩, .regular ⟨.polynomial 37,[206, 15, 172],⟨areaIndex (0,2,5),true,(328889/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[207, 196, 11],⟨areaIndex (0,2,7),true,(315853/1000000)⟩⟩, .regular ⟨.polynomial 39,[208, 196, 11],⟨areaIndex (0,2,9),true,(178101/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(178101/500000)⟩, ⟨areaIndex (0,2,7),true,(315853/1000000)⟩, ⟨areaIndex (0,2,5),true,(328889/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(37489/50000)⟩, ⟨areaIndex (1,7,9),true,(121337/1000000)⟩, ⟨areaIndex (4,6,7),true,(281/2000)⟩,
   ⟨areaIndex (4,8,9),true,(101107/500000)⟩, ⟨areaIndex (4,7,9),true,(60261/500000)⟩, ⟨areaIndex (4,6,7),true,(131053/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(28321/125000)⟩, ⟨areaIndex (1,7,8),true,(107753/500000)⟩, ⟨areaIndex (0,5,7),true,(229609/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 79,[202, 20, 162],⟨areaIndex (0,4,5),true,(141233/500000)⟩⟩, .regular ⟨.polynomial 80,[57, 197, 8],⟨areaIndex (0,4,9),true,(508531/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 198, 162],⟨areaIndex (0,5,9),true,(415609/1000000)⟩⟩, .regular ⟨.polynomial 44,[20, 18, 180],⟨areaIndex (1,2,4),true,(48367/125000)⟩⟩,
   .regular ⟨.polynomial 81,[19, 8, 11],⟨areaIndex (1,4,9),true,(78203/200000)⟩⟩, .regular ⟨.polynomial 82,[171, 21, 164],⟨areaIndex (3,5,9),true,(418431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,3,4, false⟩,[67, 188, 204, 221, 211, 198, 66],⟨areaIndex (3,4,6),true,(32639/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,4,5, false⟩,[68, 189, 205, 222, 6, 193, 36],⟨areaIndex (4,5,6),true,(202633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[158, 185, 64, 9, 159, 213],⟨areaIndex (0,3,7),false,(397123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,1,2, false⟩,[159, 186, 65, 10, 226, 5],⟨areaIndex (1,2,7),true,(74221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[160, 187, 66, 11, 52, 191],⟨areaIndex (2,3,7),true,(23673/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,5, true⟩,[161, 188, 67, 12, 159, 90, 181],⟨areaIndex (3,5,7),false,(109177/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(109177/200000)⟩, ⟨areaIndex (2,3,7),true,(23673/200000)⟩, ⟨areaIndex (1,2,7),true,(74221/500000)⟩,
   ⟨areaIndex (0,3,7),false,(397123/1000000)⟩, ⟨areaIndex (4,5,6),true,(202633/500000)⟩, ⟨areaIndex (3,4,6),true,(32639/250000)⟩,
   ⟨areaIndex (3,5,9),true,(418431/1000000)⟩, ⟨areaIndex (1,4,9),true,(78203/200000)⟩, ⟨areaIndex (1,2,4),true,(48367/125000)⟩,
   ⟨areaIndex (0,5,9),true,(415609/1000000)⟩, ⟨areaIndex (0,4,9),true,(508531/1000000)⟩, ⟨areaIndex (0,4,5),true,(141233/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,4,5, true⟩,[162, 189, 68, 13, 158, 146],⟨areaIndex (4,5,7),false,(554577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,4, true⟩,[162, 25, 210, 222, 54, 11],⟨areaIndex (0,4,6),true,(235341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[163, 26, 211, 223, 164, 37],⟨areaIndex (2,4,6),false,(65253/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,3,8, false⟩,[164, 27, 212, 224, 43, 194, 31],⟨areaIndex (3,6,8),true,(218243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,3,9, false⟩,[165, 28, 213, 225, 19, 151],⟨areaIndex (3,6,9),false,(510387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,4,8, false⟩,[166, 29, 214, 226, 219, 49, 23],⟨areaIndex (4,6,8),true,(163867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[77, 175, 214, 64, 171, 170],⟨areaIndex (0,1,7),false,(365967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[160, 11, 203, 204, 208, 79, 50],⟨areaIndex (3,6,7),true,(7531/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[99, 186, 39, 199, 20, 23, 165],⟨areaIndex (0,8,9),false,(732867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,4, true⟩,[89, 1, 34, 10, 62, 226, 7],⟨areaIndex (0,4,7),true,(310847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,8, true⟩,[90, 2, 35, 11, 73, 50, 47],⟨areaIndex (0,7,8),true,(96303/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,2,3, true⟩,[91, 3, 36, 12, 91],⟨areaIndex (2,3,7),false,(10209/40000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(10209/40000)⟩, ⟨areaIndex (0,7,8),true,(96303/500000)⟩, ⟨areaIndex (0,4,7),true,(310847/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(732867/1000000)⟩, ⟨areaIndex (3,6,7),true,(7531/62500)⟩, ⟨areaIndex (0,1,7),false,(365967/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(163867/1000000)⟩, ⟨areaIndex (3,6,9),false,(510387/1000000)⟩, ⟨areaIndex (3,6,8),true,(218243/1000000)⟩,
   ⟨areaIndex (2,4,6),false,(65253/125000)⟩, ⟨areaIndex (0,4,6),true,(235341/1000000)⟩, ⟨areaIndex (4,5,7),false,(554577/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,6), 7,3,8, false⟩,[92, 4, 37, 13, 203, 8],⟨areaIndex (3,7,8),true,(160147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[93, 5, 38, 14, 57, 193, 7],⟨areaIndex (4,7,8),true,(172367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[75, 1, 199, 15, 206, 45],⟨areaIndex (2,5,7),true,(13069/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[12, 32, 40, 204, 205, 194, 57],⟨areaIndex (3,7,9),true,(6841/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, true⟩,[16, 189, 3, 194, 107, 4],⟨areaIndex (2,3,8),false,(641439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[17, 190, 4, 195, 209, 2],⟨areaIndex (2,5,8),true,(147703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,5, true⟩,[13, 188, 2, 10, 234, 48, 27],⟨areaIndex (0,5,7),true,(246311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[18, 192, 5, 193, 72, 33, 32],⟨areaIndex (0,2,8),true,(389163/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[230, 12],⟨areaIndex (0,2,3),true,(360173/500000)⟩⟩, .regular ⟨.polynomial 53,[231, 38],⟨areaIndex (0,2,4),true,(14807/20000)⟩⟩,
   .regular ⟨.polynomial 55,[43, 230, 6],⟨areaIndex (0,3,9),true,(114097/250000)⟩⟩, .regular ⟨.polynomial 4,[4, 231, 195],⟨areaIndex (0,5,9),true,(432311/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(432311/1000000)⟩, ⟨areaIndex (0,3,9),true,(114097/250000)⟩, ⟨areaIndex (0,2,4),true,(14807/20000)⟩,
   ⟨areaIndex (0,2,3),true,(360173/500000)⟩, ⟨areaIndex (0,2,8),true,(389163/1000000)⟩, ⟨areaIndex (0,5,7),true,(246311/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(147703/1000000)⟩, ⟨areaIndex (2,3,8),false,(641439/1000000)⟩, ⟨areaIndex (3,7,9),true,(6841/50000)⟩,
   ⟨areaIndex (2,5,7),true,(13069/100000)⟩, ⟨areaIndex (4,7,8),true,(172367/1000000)⟩, ⟨areaIndex (3,7,8),true,(160147/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 57,[13, 232, 193],⟨areaIndex (0,8,9),true,(189303/500000)⟩⟩, .regular ⟨.polynomial 58,[27, 52, 214],⟨areaIndex (1,2,4),true,(195299/500000)⟩⟩,
   .regular ⟨.polynomial 60,[215, 211, 12],⟨areaIndex (2,4,8),true,(358367/1000000)⟩⟩, .regular ⟨.polynomial 62,[19, 11, 197],⟨areaIndex (3,6,9),true,(87579/250000)⟩⟩,
   .regular ⟨.polynomial 63,[202, 14, 201],⟨areaIndex (4,5,7),true,(358367/1000000)⟩⟩, .regular ⟨.polynomial 6,[8, 243, 9, 246, 191],⟨areaIndex (0,3,8),true,(72319/500000)⟩⟩,
   .regular ⟨.polynomial 64,[9, 239, 251, 7, 191],⟨areaIndex (0,3,6),true,(44761/200000)⟩⟩, .regular ⟨.polynomial 8,[45, 240, 252, 7, 192],⟨areaIndex (0,5,6),true,(72387/500000)⟩⟩,
   .regular ⟨.polynomial 65,[253, 7, 12, 241, 193],⟨areaIndex (0,6,8),true,(146023/1000000)⟩⟩, .regular ⟨.polynomial 13,[12, 222, 46, 226, 195],⟨areaIndex (2,3,7),true,(5921/50000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 224, 46, 227, 197],⟨areaIndex (2,4,9),true,(131481/1000000)⟩⟩, .regular ⟨.polynomial 66,[49, 225, 47, 227, 198],⟨areaIndex (2,5,9),true,(173391/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(173391/500000)⟩, ⟨areaIndex (2,4,9),true,(131481/1000000)⟩, ⟨areaIndex (2,3,7),true,(5921/50000)⟩,
   ⟨areaIndex (0,6,8),true,(146023/1000000)⟩, ⟨areaIndex (0,5,6),true,(72387/500000)⟩, ⟨areaIndex (0,3,6),true,(44761/200000)⟩,
   ⟨areaIndex (0,3,8),true,(72319/500000)⟩, ⟨areaIndex (4,5,7),true,(358367/1000000)⟩, ⟨areaIndex (3,6,9),true,(87579/250000)⟩,
   ⟨areaIndex (2,4,8),true,(358367/1000000)⟩, ⟨areaIndex (1,2,4),true,(195299/500000)⟩, ⟨areaIndex (0,8,9),true,(189303/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 67,[228, 221, 2, 18, 19],⟨areaIndex (2,5,7),true,(6701/50000)⟩⟩, .regular ⟨.polynomial 68,[253, 210, 18, 215, 37],⟨areaIndex (0,5,8),true,(25701/250000)⟩⟩,
   .regular ⟨.polynomial 69,[230, 211, 1, 216, 38],⟨areaIndex (2,5,8),true,(148271/1000000)⟩⟩, .regular ⟨.polynomial 71,[265, 5, 52, 240, 42],⟨areaIndex (1,2,7),true,(39291/250000)⟩⟩,
   .regular ⟨.polynomial 19,[240, 213, 62, 218, 191],⟨areaIndex (3,7,8),true,(20457/125000)⟩⟩, .regular ⟨.polynomial 83,[245, 262, 46, 270, 238, 20, 203],⟨areaIndex (1,3,6),true,(106957/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[246, 55, 114, 271, 243, 20, 205],⟨areaIndex (1,4,7),true,(4801/31250)⟩⟩, .regular ⟨.polynomial 23,[264, 0, 253, 17, 56, 240, 210],⟨areaIndex (2,6,7),true,(136941/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[265, 51, 253, 18, 56, 241, 211],⟨areaIndex (2,6,9),true,(181161/1000000)⟩⟩, .regular ⟨.polynomial 26,[236, 271, 15, 5, 25, 246, 208],⟨areaIndex (1,7,8),true,(11047/50000)⟩⟩,
   .regular ⟨.polynomial 74,[15, 235, 38, 24, 256, 239, 43],⟨areaIndex (0,3,7),true,(231859/1000000)⟩⟩, .regular ⟨.polynomial 84,[237, 37, 24, 236, 59, 119, 210],⟨areaIndex (4,7,9),true,(127169/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(127169/1000000)⟩, ⟨areaIndex (0,3,7),true,(231859/1000000)⟩, ⟨areaIndex (1,7,8),true,(11047/50000)⟩,
   ⟨areaIndex (2,6,9),true,(181161/1000000)⟩, ⟨areaIndex (2,6,7),true,(136941/1000000)⟩, ⟨areaIndex (1,4,7),true,(4801/31250)⟩,
   ⟨areaIndex (1,3,6),true,(106957/1000000)⟩, ⟨areaIndex (3,7,8),true,(20457/125000)⟩, ⟨areaIndex (1,2,7),true,(39291/250000)⟩,
   ⟨areaIndex (2,5,8),true,(148271/1000000)⟩, ⟨areaIndex (0,5,8),true,(25701/250000)⟩, ⟨areaIndex (2,5,7),true,(6701/50000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 77,[54, 21, 12, 228, 238, 222, 139],⟨areaIndex (4,8,9),true,(10521/50000)⟩⟩, .regular ⟨.polynomial 33,[242, 259, 266, 5, 27, 41, 212],⟨areaIndex (4,6,7),true,(71947/500000)⟩⟩,
   .regular ⟨.polynomial 35,[248, 220, 246, 2, 247, 222, 188],⟨areaIndex (1,7,9),true,(61113/500000)⟩⟩, .regular ⟨.polynomial 78,[214, 63, 198],⟨areaIndex (0,3,9),false,(145831/200000)⟩⟩,
   .regular ⟨.polynomial 37,[273, 20, 239],⟨areaIndex (0,2,5),true,(165387/500000)⟩⟩, .regular ⟨.polynomial 38,[274, 263, 9],⟨areaIndex (0,2,7),true,(322941/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[275, 263, 9],⟨areaIndex (0,2,9),true,(367161/1000000)⟩⟩, .regular ⟨.polynomial 79,[269, 17, 229],⟨areaIndex (0,4,5),true,(72201/250000)⟩⟩,
   .regular ⟨.polynomial 80,[46, 264, 8],⟨areaIndex (0,4,9),true,(66377/125000)⟩⟩, .regular ⟨.polynomial 44,[17, 14, 246],⟨areaIndex (1,2,4),true,(100949/250000)⟩⟩,
   .regular ⟨.polynomial 85,[16, 199, 53],⟨areaIndex (1,3,9),false,(25869/40000)⟩⟩, .regular ⟨.polynomial 81,[16, 8, 11],⟨areaIndex (1,4,9),true,(403027/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(403027/1000000)⟩, ⟨areaIndex (1,3,9),false,(25869/40000)⟩, ⟨areaIndex (1,2,4),true,(100949/250000)⟩,
   ⟨areaIndex (0,4,9),true,(66377/125000)⟩, ⟨areaIndex (0,4,5),true,(72201/250000)⟩, ⟨areaIndex (0,2,9),true,(367161/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(322941/1000000)⟩, ⟨areaIndex (0,2,5),true,(165387/500000)⟩, ⟨areaIndex (0,3,9),false,(145831/200000)⟩,
   ⟨areaIndex (1,7,9),true,(61113/500000)⟩, ⟨areaIndex (4,6,7),true,(71947/500000)⟩, ⟨areaIndex (4,8,9),true,(10521/50000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 47,[238, 19, 233],⟨areaIndex (3,5,7),true,(43707/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,3,4, false⟩,[54, 255, 271, 288, 278, 265, 133],⟨areaIndex (3,4,6),true,(130691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,4,5, false⟩,[55, 256, 272, 289, 6, 260, 33],⟨areaIndex (4,5,6),true,(8189/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[225, 252, 53, 9, 226, 280],⟨areaIndex (0,3,7),false,(389083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,1,2, false⟩,[226, 253, 54, 10, 293, 6],⟨areaIndex (1,2,7),true,(15773/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[227, 254, 55, 11, 44, 258],⟨areaIndex (2,3,7),true,(29843/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,5, true⟩,[228, 255, 56, 12, 226, 157, 248],⟨areaIndex (3,5,7),false,(107569/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, true⟩,[229, 256, 57, 13, 225, 213],⟨areaIndex (4,5,7),false,(547489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,4, true⟩,[229, 23, 277, 289, 46, 11],⟨areaIndex (0,4,6),true,(241803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[230, 24, 278, 290, 16, 45],⟨areaIndex (0,5,6),true,(36283/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[231, 25, 279, 291, 232, 35],⟨areaIndex (2,4,6),false,(521233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,3,9, false⟩,[232, 26, 280, 292, 19, 218],⟨areaIndex (3,6,9),false,(497607/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,6,9),false,(497607/1000000)⟩, ⟨areaIndex (2,4,6),false,(521233/1000000)⟩, ⟨areaIndex (0,5,6),true,(36283/250000)⟩,
   ⟨areaIndex (0,4,6),true,(241803/1000000)⟩, ⟨areaIndex (4,5,7),false,(547489/1000000)⟩, ⟨areaIndex (3,5,7),false,(107569/200000)⟩,
   ⟨areaIndex (2,3,7),true,(29843/250000)⟩, ⟨areaIndex (1,2,7),true,(15773/100000)⟩, ⟨areaIndex (0,3,7),false,(389083/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(8189/20000)⟩, ⟨areaIndex (3,4,6),true,(130691/1000000)⟩, ⟨areaIndex (3,5,7),true,(43707/125000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 6,4,8, false⟩,[233, 27, 281, 293, 286, 45, 23],⟨areaIndex (4,6,8),true,(82901/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[64, 242, 281, 62, 238, 237],⟨areaIndex (0,1,7),false,(182523/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[227, 11, 270, 271, 275, 146, 13],⟨areaIndex (3,6,7),true,(60469/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[166, 253, 36, 266, 20, 23, 232],⟨areaIndex (0,8,9),false,(727563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,9, true⟩,[167, 254, 37, 267, 281, 17, 226],⟨areaIndex (1,8,9),false,(791677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,4, true⟩,[157, 2, 33, 11, 55, 294, 8],⟨areaIndex (0,4,7),true,(157891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,8, true⟩,[158, 3, 34, 12, 58, 48, 45],⟨areaIndex (0,7,8),true,(203457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[159, 4, 35, 13, 52, 259, 6],⟨areaIndex (4,7,8),true,(173667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[9, 30, 36, 269, 270, 259, 52],⟨areaIndex (3,7,9),true,(138911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,5, true⟩,[9, 251, 0, 6, 297, 11, 57],⟨areaIndex (0,5,7),true,(254547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,3,9, false⟩,[10, 252, 1, 7, 10],⟨areaIndex (3,7,9),false,(283669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[15, 256, 3, 257, 61, 30, 29],⟨areaIndex (0,2,8),true,(396329/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(396329/1000000)⟩, ⟨areaIndex (3,7,9),false,(283669/1000000)⟩, ⟨areaIndex (0,5,7),true,(254547/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(138911/1000000)⟩, ⟨areaIndex (4,7,8),true,(173667/1000000)⟩, ⟨areaIndex (0,7,8),true,(203457/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(157891/500000)⟩, ⟨areaIndex (1,8,9),false,(791677/1000000)⟩, ⟨areaIndex (0,8,9),false,(727563/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(60469/500000)⟩, ⟨areaIndex (0,1,7),false,(182523/500000)⟩, ⟨areaIndex (4,6,8),true,(82901/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 52,[294, 9],⟨areaIndex (0,2,3),true,(180197/250000)⟩⟩, .regular ⟨.polynomial 53,[295, 35],⟨areaIndex (0,2,4),true,(11621/15625)⟩⟩,
   .regular ⟨.polynomial 54,[307, 16, 273],⟨areaIndex (0,2,5),true,(82783/250000)⟩⟩, .regular ⟨.polynomial 55,[40, 295, 6],⟨areaIndex (0,3,9),true,(46377/100000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 296, 260],⟨areaIndex (0,5,9),true,(440547/1000000)⟩⟩, .regular ⟨.polynomial 57,[10, 297, 258],⟨areaIndex (0,8,9),true,(389457/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[25, 47, 279],⟨areaIndex (1,2,4),true,(202181/500000)⟩⟩, .regular ⟨.polynomial 60,[280, 276, 11],⟨areaIndex (2,4,8),true,(359667/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[17, 11, 262],⟨areaIndex (3,6,9),true,(352849/1000000)⟩⟩, .regular ⟨.polynomial 63,[267, 13, 266],⟨areaIndex (4,5,7),true,(359667/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 308, 10, 311, 256],⟨areaIndex (0,3,8),true,(145949/1000000)⟩⟩, .regular ⟨.polynomial 64,[10, 304, 316, 7, 256],⟨areaIndex (0,3,6),true,(225293/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(225293/1000000)⟩, ⟨areaIndex (0,3,8),true,(145949/1000000)⟩, ⟨areaIndex (4,5,7),true,(359667/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(352849/1000000)⟩, ⟨areaIndex (2,4,8),true,(359667/1000000)⟩, ⟨areaIndex (1,2,4),true,(202181/500000)⟩,
   ⟨areaIndex (0,8,9),true,(389457/1000000)⟩, ⟨areaIndex (0,5,9),true,(440547/1000000)⟩, ⟨areaIndex (0,3,9),true,(46377/100000)⟩,
   ⟨areaIndex (0,2,5),true,(82783/250000)⟩, ⟨areaIndex (0,2,4),true,(11621/15625)⟩, ⟨areaIndex (0,2,3),true,(180197/250000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 8,[9, 305, 317, 7, 257],⟨areaIndex (0,5,6),true,(146767/1000000)⟩⟩, .regular ⟨.polynomial 65,[318, 7, 13, 306, 258],⟨areaIndex (0,6,8),true,(2989/20000)⟩⟩,
   .regular ⟨.polynomial 13,[13, 287, 44, 291, 260],⟨areaIndex (2,3,7),true,(59709/500000)⟩⟩, .regular ⟨.polynomial 14,[13, 289, 44, 292, 262],⟨areaIndex (2,4,9),true,(133391/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[13, 290, 45, 292, 263],⟨areaIndex (2,5,9),true,(44573/125000)⟩⟩, .regular ⟨.polynomial 68,[317, 274, 19, 279, 34],⟨areaIndex (0,5,8),true,(21153/200000)⟩⟩,
   .regular ⟨.polynomial 71,[328, 3, 48, 303, 38],⟨areaIndex (1,2,7),true,(162821/1000000)⟩⟩, .regular ⟨.polynomial 19,[303, 276, 57, 281, 254],⟨areaIndex (3,7,8),true,(82597/500000)⟩⟩,
   .regular ⟨.polynomial 83,[308, 325, 42, 333, 301, 19, 266],⟨areaIndex (1,3,6),true,(53509/500000)⟩⟩, .regular ⟨.polynomial 20,[309, 51, 177, 334, 306, 19, 268],⟨areaIndex (1,4,7),true,(77687/500000)⟩⟩,
   .regular ⟨.polynomial 23,[327, 0, 316, 15, 52, 303, 273],⟨areaIndex (2,6,7),true,(70269/500000)⟩⟩, .regular ⟨.polynomial 24,[328, 47, 316, 16, 52, 304, 274],⟨areaIndex (2,6,9),true,(18701/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(18701/100000)⟩, ⟨areaIndex (2,6,7),true,(70269/500000)⟩, ⟨areaIndex (1,4,7),true,(77687/500000)⟩,
   ⟨areaIndex (1,3,6),true,(53509/500000)⟩, ⟨areaIndex (3,7,8),true,(82597/500000)⟩, ⟨areaIndex (1,2,7),true,(162821/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(21153/200000)⟩, ⟨areaIndex (2,5,9),true,(44573/125000)⟩, ⟨areaIndex (2,4,9),true,(133391/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(59709/500000)⟩, ⟨areaIndex (0,6,8),true,(2989/20000)⟩, ⟨areaIndex (0,5,6),true,(146767/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 26,[299, 334, 13, 5, 24, 309, 271],⟨areaIndex (1,7,8),true,(222951/1000000)⟩⟩, .regular ⟨.polynomial 74,[13, 298, 34, 23, 319, 302, 38],⟨areaIndex (0,3,7),true,(58473/250000)⟩⟩,
   .regular ⟨.polynomial 84,[300, 32, 22, 299, 55, 182, 273],⟨areaIndex (4,7,9),true,(64919/500000)⟩⟩, .regular ⟨.polynomial 77,[117, 19, 10, 291, 301, 285, 202],⟨areaIndex (4,8,9),true,(8481/40000)⟩⟩,
   .regular ⟨.polynomial 31,[27, 283, 302, 10, 57, 290, 60],⟨areaIndex (2,5,8),true,(38063/250000)⟩⟩, .regular ⟨.polynomial 33,[306, 323, 330, 6, 27, 38, 276],⟨areaIndex (4,6,7),true,(14543/100000)⟩⟩,
   .regular ⟨.polynomial 35,[312, 284, 310, 3, 311, 286, 252],⟨areaIndex (1,7,9),true,(122583/1000000)⟩⟩, .regular ⟨.polynomial 78,[278, 60, 262],⟨areaIndex (0,3,9),false,(179549/250000)⟩⟩,
   .regular ⟨.polynomial 37,[337, 19, 303],⟨areaIndex (0,2,5),true,(332767/1000000)⟩⟩, .regular ⟨.polynomial 38,[338, 327, 10],⟨areaIndex (0,2,7),true,(163269/500000)⟩⟩,
   .regular ⟨.polynomial 39,[339, 327, 10],⟨areaIndex (0,2,9),true,(37301/100000)⟩⟩, .regular ⟨.polynomial 79,[333, 17, 293],⟨areaIndex (0,4,5),true,(58353/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(58353/200000)⟩, ⟨areaIndex (0,2,9),true,(37301/100000)⟩, ⟨areaIndex (0,2,7),true,(163269/500000)⟩,
   ⟨areaIndex (0,2,5),true,(332767/1000000)⟩, ⟨areaIndex (0,3,9),false,(179549/250000)⟩, ⟨areaIndex (1,7,9),true,(122583/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(14543/100000)⟩, ⟨areaIndex (2,5,8),true,(38063/250000)⟩, ⟨areaIndex (4,8,9),true,(8481/40000)⟩,
   ⟨areaIndex (4,7,9),true,(64919/500000)⟩, ⟨areaIndex (0,3,7),true,(58473/250000)⟩, ⟨areaIndex (1,7,8),true,(222951/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 80,[42, 328, 9],⟨areaIndex (0,4,9),true,(26931/50000)⟩⟩, .regular ⟨.polynomial 44,[18, 15, 310],⟨areaIndex (1,2,4),true,(82239/200000)⟩⟩,
   .regular ⟨.polynomial 85,[17, 263, 50],⟨areaIndex (1,3,9),false,(158471/250000)⟩⟩, .regular ⟨.polynomial 81,[17, 8, 12],⟨areaIndex (1,4,9),true,(81559/200000)⟩⟩,
   .regular ⟨.polynomial 47,[302, 20, 297],⟨areaIndex (3,5,7),true,(175597/500000)⟩⟩, .regular ⟨.polynomial 86,[58, 42, 297],⟨areaIndex (3,5,9),false,(364257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,3,4, false⟩,[52, 320, 336, 353, 343, 330, 198],⟨areaIndex (3,4,6),true,(65383/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,4,5, false⟩,[53, 321, 337, 354, 7, 325, 33],⟨areaIndex (4,5,6),true,(205769/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[290, 317, 50, 10, 291, 345],⟨areaIndex (0,3,7),false,(385003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,4, false⟩,[291, 318, 51, 11, 291],⟨areaIndex (0,4,7),false,(462039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[292, 319, 52, 12, 45, 323],⟨areaIndex (2,3,7),true,(59951/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,5, true⟩,[293, 320, 53, 13, 291, 222, 313],⟨areaIndex (3,5,7),false,(106753/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(106753/200000)⟩, ⟨areaIndex (2,3,7),true,(59951/500000)⟩, ⟨areaIndex (0,4,7),false,(462039/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(385003/1000000)⟩, ⟨areaIndex (4,5,6),true,(205769/500000)⟩, ⟨areaIndex (3,4,6),true,(65383/500000)⟩,
   ⟨areaIndex (3,5,9),false,(364257/500000)⟩, ⟨areaIndex (3,5,7),true,(175597/500000)⟩, ⟨areaIndex (1,4,9),true,(81559/200000)⟩,
   ⟨areaIndex (1,3,9),false,(158471/250000)⟩, ⟨areaIndex (1,2,4),true,(82239/200000)⟩, ⟨areaIndex (0,4,9),true,(26931/50000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,4,5, true⟩,[294, 321, 54, 14, 290, 278],⟨areaIndex (4,5,7),false,(135973/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,4, true⟩,[294, 25, 342, 354, 47, 12],⟨areaIndex (0,4,6),true,(48779/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[295, 26, 343, 355, 17, 45],⟨areaIndex (0,5,6),true,(73539/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[296, 27, 344, 356, 297, 35],⟨areaIndex (2,4,6),false,(52087/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,3,9, false⟩,[297, 28, 345, 357, 20, 283],⟨areaIndex (3,6,9),false,(490817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,4,8, false⟩,[298, 29, 346, 358, 351, 45, 25],⟨areaIndex (4,6,8),true,(33271/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[62, 307, 346, 59, 303, 302],⟨areaIndex (0,1,7),false,(364577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[292, 11, 335, 336, 340, 211, 14],⟨areaIndex (3,6,7),true,(1211/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[63, 309, 25, 31, 344, 320, 319],⟨areaIndex (3,4,7),true,(101221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[232, 319, 28, 332, 22, 25, 298],⟨areaIndex (0,8,9),false,(724461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,4, true⟩,[222, 2, 35, 11, 56, 359, 8],⟨areaIndex (0,4,7),true,(317369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[223, 3, 36, 12, 51, 323, 5],⟨areaIndex (4,7,8),true,(174271/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(174271/1000000)⟩, ⟨areaIndex (0,4,7),true,(317369/1000000)⟩, ⟨areaIndex (0,8,9),false,(724461/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(101221/1000000)⟩, ⟨areaIndex (3,6,7),true,(1211/10000)⟩, ⟨areaIndex (0,1,7),false,(364577/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(33271/200000)⟩, ⟨areaIndex (3,6,9),false,(490817/1000000)⟩, ⟨areaIndex (2,4,6),false,(52087/100000)⟩,
   ⟨areaIndex (0,5,6),true,(73539/500000)⟩, ⟨areaIndex (0,4,6),true,(48779/200000)⟩, ⟨areaIndex (4,5,7),false,(135973/250000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[8, 30, 37, 333, 334, 323, 51],⟨areaIndex (3,7,9),true,(27879/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,9, true⟩,[19, 316, 173, 323, 22, 295],⟨areaIndex (1,8,9),false,(157309/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,5, true⟩,[9, 316, 1, 6, 362, 11, 57],⟨areaIndex (0,5,7),true,(51857/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[10, 317, 2, 7, 52, 49, 57],⟨areaIndex (0,7,8),true,(12939/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,3,9, false⟩,[11, 318, 3, 8, 11],⟨areaIndex (3,7,9),false,(276717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[16, 322, 5, 323, 63, 32, 31],⟨areaIndex (0,2,8),true,(399871/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[360, 10],⟨areaIndex (0,2,3),true,(14419/20000)⟩⟩, .regular ⟨.polynomial 53,[361, 37],⟨areaIndex (0,2,4),true,(2329/3125)⟩⟩,
   .regular ⟨.polynomial 54,[373, 17, 339],⟨areaIndex (0,2,5),true,(166539/500000)⟩⟩, .regular ⟨.polynomial 55,[43, 361, 8],⟨areaIndex (0,3,9),true,(466287/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 362, 326],⟨areaIndex (0,5,9),true,(89057/200000)⟩⟩, .regular ⟨.polynomial 57,[7, 363, 324],⟨areaIndex (0,8,9),true,(6141/15625)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(6141/15625)⟩, ⟨areaIndex (0,5,9),true,(89057/200000)⟩, ⟨areaIndex (0,3,9),true,(466287/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(166539/500000)⟩, ⟨areaIndex (0,2,4),true,(2329/3125)⟩, ⟨areaIndex (0,2,3),true,(14419/20000)⟩,
   ⟨areaIndex (0,2,8),true,(399871/1000000)⟩, ⟨areaIndex (3,7,9),false,(276717/1000000)⟩, ⟨areaIndex (0,7,8),true,(12939/62500)⟩,
   ⟨areaIndex (0,5,7),true,(51857/200000)⟩, ⟨areaIndex (1,8,9),false,(157309/200000)⟩, ⟨areaIndex (3,7,9),true,(27879/200000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 60,[345, 341, 12],⟨areaIndex (2,4,8),true,(360271/1000000)⟩⟩, .regular ⟨.polynomial 62,[17, 12, 327],⟨areaIndex (3,6,9),true,(70699/200000)⟩⟩,
   .regular ⟨.polynomial 63,[332, 14, 331],⟨areaIndex (4,5,7),true,(360271/1000000)⟩⟩, .regular ⟨.polynomial 6,[8, 373, 9, 376, 321],⟨areaIndex (0,3,8),true,(146591/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[9, 369, 381, 6, 321],⟨areaIndex (0,3,6),true,(112901/500000)⟩⟩, .regular ⟨.polynomial 8,[8, 370, 382, 6, 322],⟨areaIndex (0,5,6),true,(74019/500000)⟩⟩,
   .regular ⟨.polynomial 65,[383, 6, 12, 371, 323],⟨areaIndex (0,6,8),true,(75401/500000)⟩⟩, .regular ⟨.polynomial 14,[11, 353, 44, 356, 326],⟨areaIndex (2,4,9),true,(134381/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[11, 354, 45, 356, 327],⟨areaIndex (2,5,9),true,(180949/500000)⟩⟩, .regular ⟨.polynomial 68,[381, 338, 18, 343, 33],⟨areaIndex (0,5,8),true,(107399/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[392, 355, 48, 60, 36],⟨areaIndex (1,2,7),true,(33193/200000)⟩⟩, .regular ⟨.polynomial 88,[393, 22, 375, 368, 38],⟨areaIndex (1,7,9),true,(3087/25000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(3087/25000)⟩, ⟨areaIndex (1,2,7),true,(33193/200000)⟩, ⟨areaIndex (0,5,8),true,(107399/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(180949/500000)⟩, ⟨areaIndex (2,4,9),true,(134381/1000000)⟩, ⟨areaIndex (0,6,8),true,(75401/500000)⟩,
   ⟨areaIndex (0,5,6),true,(74019/500000)⟩, ⟨areaIndex (0,3,6),true,(112901/500000)⟩, ⟨areaIndex (0,3,8),true,(146591/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(360271/1000000)⟩, ⟨areaIndex (3,6,9),true,(70699/200000)⟩, ⟨areaIndex (2,4,8),true,(360271/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 19,[368, 341, 59, 346, 319],⟨areaIndex (3,7,8),true,(165763/1000000)⟩⟩, .regular ⟨.polynomial 83,[373, 390, 42, 398, 366, 18, 331],⟨areaIndex (1,3,6),true,(107043/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[374, 52, 29, 399, 371, 18, 333],⟨areaIndex (1,4,7),true,(78121/500000)⟩⟩, .regular ⟨.polynomial 23,[392, 0, 381, 49, 53, 368, 338],⟨areaIndex (2,6,7),true,(142337/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[393, 48, 381, 50, 53, 369, 339],⟨areaIndex (2,6,9),true,(47447/250000)⟩⟩, .regular ⟨.polynomial 26,[364, 399, 13, 6, 23, 374, 336],⟨areaIndex (1,7,8),true,(22401/100000)⟩⟩,
   .regular ⟨.polynomial 74,[13, 363, 34, 22, 384, 367, 38],⟨areaIndex (0,3,7),true,(117367/500000)⟩⟩, .regular ⟨.polynomial 84,[365, 32, 21, 364, 56, 34, 338],⟨areaIndex (4,7,9),true,(131009/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[182, 19, 11, 356, 366, 350, 267],⟨areaIndex (4,8,9),true,(212849/1000000)⟩⟩, .regular ⟨.polynomial 31,[26, 348, 367, 11, 58, 355, 61],⟨areaIndex (2,5,8),true,(31113/200000)⟩⟩,
   .regular ⟨.polynomial 33,[371, 388, 395, 6, 26, 38, 341],⟨areaIndex (4,6,7),true,(36531/250000)⟩⟩, .regular ⟨.polynomial 78,[342, 60, 326],⟨areaIndex (0,3,9),false,(712347/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,9),false,(712347/1000000)⟩, ⟨areaIndex (4,6,7),true,(36531/250000)⟩, ⟨areaIndex (2,5,8),true,(31113/200000)⟩,
   ⟨areaIndex (4,8,9),true,(212849/1000000)⟩, ⟨areaIndex (4,7,9),true,(131009/1000000)⟩, ⟨areaIndex (0,3,7),true,(117367/500000)⟩,
   ⟨areaIndex (1,7,8),true,(22401/100000)⟩, ⟨areaIndex (2,6,9),true,(47447/250000)⟩, ⟨areaIndex (2,6,7),true,(142337/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(78121/500000)⟩, ⟨areaIndex (1,3,6),true,(107043/1000000)⟩, ⟨areaIndex (3,7,8),true,(165763/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 37,[401, 18, 367],⟨areaIndex (0,2,5),true,(167019/500000)⟩⟩, .regular ⟨.polynomial 38,[402, 391, 9],⟨areaIndex (0,2,7),true,(328337/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[403, 391, 9],⟨areaIndex (0,2,9),true,(93947/250000)⟩⟩, .regular ⟨.polynomial 79,[397, 17, 357],⟨areaIndex (0,4,5),true,(293399/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[41, 392, 8],⟨areaIndex (0,4,9),true,(270689/500000)⟩⟩, .regular ⟨.polynomial 44,[18, 14, 374],⟨areaIndex (1,2,4),true,(415207/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[16, 327, 49],⟨areaIndex (1,3,9),false,(627069/1000000)⟩⟩, .regular ⟨.polynomial 81,[16, 19, 11],⟨areaIndex (1,4,9),true,(410731/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[366, 19, 361],⟨areaIndex (3,5,7),true,(351763/1000000)⟩⟩, .regular ⟨.polynomial 86,[57, 40, 361],⟨areaIndex (3,5,9),false,(358741/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,3,4, false⟩,[51, 384, 400, 417, 407, 394, 49],⟨areaIndex (3,4,6),true,(16353/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,4,5, false⟩,[52, 385, 401, 418, 7, 389, 32],⟨areaIndex (4,5,6),true,(206323/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(206323/500000)⟩, ⟨areaIndex (3,4,6),true,(16353/125000)⟩, ⟨areaIndex (3,5,9),false,(358741/500000)⟩,
   ⟨areaIndex (3,5,7),true,(351763/1000000)⟩, ⟨areaIndex (1,4,9),true,(410731/1000000)⟩, ⟨areaIndex (1,3,9),false,(627069/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(415207/1000000)⟩, ⟨areaIndex (0,4,9),true,(270689/500000)⟩, ⟨areaIndex (0,4,5),true,(293399/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(93947/250000)⟩, ⟨areaIndex (0,2,7),true,(328337/1000000)⟩, ⟨areaIndex (0,2,5),true,(167019/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[354, 381, 49, 10, 355, 409],⟨areaIndex (0,3,7),false,(191481/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,4, false⟩,[355, 382, 50, 11, 355],⟨areaIndex (0,4,7),false,(5753/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[356, 383, 51, 12, 43, 387],⟨areaIndex (2,3,7),true,(751/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,5, true⟩,[357, 384, 52, 13, 355, 286, 377],⟨areaIndex (3,5,7),false,(132931/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, true⟩,[358, 385, 53, 14, 354, 342],⟨areaIndex (4,5,7),false,(542093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,4, true⟩,[358, 24, 406, 418, 45, 12],⟨areaIndex (0,4,6),true,(244711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[359, 25, 407, 419, 17, 43],⟨areaIndex (0,5,6),true,(7411/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[360, 26, 408, 420, 361, 35],⟨areaIndex (2,4,6),false,(260341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,3,9, false⟩,[361, 27, 409, 421, 20, 347],⟨areaIndex (3,6,9),false,(487193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,4,8, false⟩,[362, 28, 410, 422, 415, 44, 24],⟨areaIndex (4,6,8),true,(166627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[60, 371, 410, 54, 367, 366],⟨areaIndex (0,1,7),false,(3643/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[356, 11, 399, 400, 404, 62, 14],⟨areaIndex (3,6,7),true,(30291/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,6,7),true,(30291/250000)⟩, ⟨areaIndex (0,1,7),false,(3643/10000)⟩, ⟨areaIndex (4,6,8),true,(166627/1000000)⟩,
   ⟨areaIndex (3,6,9),false,(487193/1000000)⟩, ⟨areaIndex (2,4,6),false,(260341/500000)⟩, ⟨areaIndex (0,5,6),true,(7411/50000)⟩,
   ⟨areaIndex (0,4,6),true,(244711/1000000)⟩, ⟨areaIndex (4,5,7),false,(542093/1000000)⟩, ⟨areaIndex (3,5,7),false,(132931/250000)⟩,
   ⟨areaIndex (2,3,7),true,(751/6250)⟩, ⟨areaIndex (0,4,7),false,(5753/12500)⟩, ⟨areaIndex (0,3,7),false,(191481/500000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[58, 373, 36, 30, 408, 384, 383],⟨areaIndex (3,4,7),true,(50637/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[296, 383, 27, 396, 22, 25, 362],⟨areaIndex (0,8,9),false,(361291/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,4, true⟩,[286, 2, 34, 11, 54, 423, 8],⟨areaIndex (0,4,7),true,(318051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[287, 3, 35, 12, 50, 387, 5],⟨areaIndex (4,7,8),true,(21819/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[8, 29, 36, 397, 398, 387, 50],⟨areaIndex (3,7,9),true,(139527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,9, true⟩,[19, 380, 237, 387, 22, 359],⟨areaIndex (1,8,9),false,(391593/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,5, true⟩,[9, 380, 1, 6, 426, 11, 55],⟨areaIndex (0,5,7),true,(261977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[10, 381, 2, 7, 51, 48, 55],⟨areaIndex (0,7,8),true,(52271/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,3,9, false⟩,[11, 382, 3, 8, 11],⟨areaIndex (3,7,9),false,(273029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[16, 386, 5, 387, 61, 32, 31],⟨areaIndex (0,2,8),true,(200851/500000)⟩⟩,
   .regular ⟨.polynomial 52,[424, 10],⟨areaIndex (0,2,3),true,(360507/500000)⟩⟩, .regular ⟨.polynomial 53,[425, 36],⟨areaIndex (0,2,4),true,(372987/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(372987/500000)⟩, ⟨areaIndex (0,2,3),true,(360507/500000)⟩, ⟨areaIndex (0,2,8),true,(200851/500000)⟩,
   ⟨areaIndex (3,7,9),false,(273029/1000000)⟩, ⟨areaIndex (0,7,8),true,(52271/250000)⟩, ⟨areaIndex (0,5,7),true,(261977/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(391593/500000)⟩, ⟨areaIndex (3,7,9),true,(139527/1000000)⟩, ⟨areaIndex (4,7,8),true,(21819/125000)⟩,
   ⟨areaIndex (0,4,7),true,(318051/1000000)⟩, ⟨areaIndex (0,8,9),false,(361291/500000)⟩, ⟨areaIndex (3,4,7),true,(50637/500000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 54,[437, 17, 403],⟨areaIndex (0,2,5),true,(16711/50000)⟩⟩, .regular ⟨.polynomial 55,[42, 425, 8],⟨areaIndex (0,3,9),true,(467261/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 426, 390],⟨areaIndex (0,5,9),true,(447977/1000000)⟩⟩, .regular ⟨.polynomial 57,[7, 427, 388],⟨areaIndex (0,8,9),true,(98771/250000)⟩⟩,
   .regular ⟨.polynomial 89,[25, 48, 16],⟨areaIndex (2,3,6),true,(383661/1000000)⟩⟩, .regular ⟨.polynomial 60,[410, 406, 13],⟨areaIndex (2,4,8),true,(45069/125000)⟩⟩,
   .regular ⟨.polynomial 62,[18, 13, 392],⟨areaIndex (3,6,9),true,(353691/1000000)⟩⟩, .regular ⟨.polynomial 63,[397, 15, 396],⟨areaIndex (4,5,7),true,(45069/125000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 438, 10, 441, 386],⟨areaIndex (0,3,8),true,(3673/25000)⟩⟩, .regular ⟨.polynomial 8,[8, 434, 446, 6, 386],⟨areaIndex (0,5,6),true,(148767/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[447, 6, 12, 435, 387],⟨areaIndex (0,6,8),true,(75771/500000)⟩⟩, .regular ⟨.polynomial 14,[11, 417, 44, 420, 390],⟨areaIndex (2,4,9),true,(134847/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(134847/1000000)⟩, ⟨areaIndex (0,6,8),true,(75771/500000)⟩, ⟨areaIndex (0,5,6),true,(148767/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(3673/25000)⟩, ⟨areaIndex (4,5,7),true,(45069/125000)⟩, ⟨areaIndex (3,6,9),true,(353691/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(45069/125000)⟩, ⟨areaIndex (2,3,6),true,(383661/1000000)⟩, ⟨areaIndex (0,8,9),true,(98771/250000)⟩,
   ⟨areaIndex (0,5,9),true,(447977/1000000)⟩, ⟨areaIndex (0,3,9),true,(467261/1000000)⟩, ⟨areaIndex (0,2,5),true,(16711/50000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 66,[11, 418, 45, 420, 391],⟨areaIndex (2,5,9),true,(72889/200000)⟩⟩, .regular ⟨.polynomial 68,[445, 402, 18, 407, 33],⟨areaIndex (0,5,8),true,(54141/500000)⟩⟩,
   .regular ⟨.polynomial 90,[451, 7, 439, 9, 370],⟨areaIndex (0,3,6),true,(22633/100000)⟩⟩, .regular ⟨.polynomial 87,[457, 420, 49, 60, 37],⟨areaIndex (1,2,7),true,(1049/6250)⟩⟩,
   .regular ⟨.polynomial 88,[458, 23, 440, 433, 39],⟨areaIndex (1,7,9),true,(62117/500000)⟩⟩, .regular ⟨.polynomial 19,[433, 406, 59, 411, 384],⟨areaIndex (3,7,8),true,(166063/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[438, 455, 43, 463, 431, 19, 396],⟨areaIndex (1,3,6),true,(6691/62500)⟩⟩, .regular ⟨.polynomial 20,[439, 53, 30, 464, 436, 19, 398],⟨areaIndex (1,4,7),true,(156671/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[457, 0, 446, 50, 54, 433, 403],⟨areaIndex (2,6,7),true,(143331/1000000)⟩⟩, .regular ⟨.polynomial 24,[458, 49, 446, 51, 54, 434, 404],⟨areaIndex (2,6,9),true,(191337/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[429, 464, 13, 6, 24, 439, 401],⟨areaIndex (1,7,8),true,(224603/1000000)⟩⟩, .regular ⟨.polynomial 74,[8, 428, 35, 23, 449, 432, 39],⟨areaIndex (0,3,7),true,(117583/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(117583/500000)⟩, ⟨areaIndex (1,7,8),true,(224603/1000000)⟩, ⟨areaIndex (2,6,9),true,(191337/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(143331/1000000)⟩, ⟨areaIndex (1,4,7),true,(156671/1000000)⟩, ⟨areaIndex (1,3,6),true,(6691/62500)⟩,
   ⟨areaIndex (3,7,8),true,(166063/1000000)⟩, ⟨areaIndex (1,7,9),true,(62117/500000)⟩, ⟨areaIndex (1,2,7),true,(1049/6250)⟩,
   ⟨areaIndex (0,3,6),true,(22633/100000)⟩, ⟨areaIndex (0,5,8),true,(54141/500000)⟩, ⟨areaIndex (2,5,9),true,(72889/200000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 84,[430, 33, 22, 429, 57, 35, 403],⟨areaIndex (4,7,9),true,(32887/250000)⟩⟩, .regular ⟨.polynomial 77,[247, 19, 12, 421, 431, 415, 332],⟨areaIndex (4,8,9),true,(213239/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[27, 413, 432, 12, 59, 420, 62],⟨areaIndex (2,5,8),true,(9833/62500)⟩⟩, .regular ⟨.polynomial 33,[436, 453, 460, 6, 27, 39, 406],⟨areaIndex (4,6,7),true,(146463/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[407, 61, 391],⟨areaIndex (0,3,9),false,(709569/1000000)⟩⟩, .regular ⟨.polynomial 37,[466, 19, 432],⟨areaIndex (0,2,5),true,(334767/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[467, 456, 9],⟨areaIndex (0,2,7),true,(329331/1000000)⟩⟩, .regular ⟨.polynomial 39,[468, 456, 9],⟨areaIndex (0,2,9),true,(377337/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[462, 18, 422],⟨areaIndex (0,4,5),true,(147141/500000)⟩⟩, .regular ⟨.polynomial 80,[42, 457, 8],⟨areaIndex (0,4,9),true,(542599/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[18, 14, 439],⟨areaIndex (1,2,4),true,(417511/1000000)⟩⟩, .regular ⟨.polynomial 85,[16, 392, 50],⟨areaIndex (1,3,9),false,(77929/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,3,9),false,(77929/125000)⟩, ⟨areaIndex (1,2,4),true,(417511/1000000)⟩, ⟨areaIndex (0,4,9),true,(542599/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(147141/500000)⟩, ⟨areaIndex (0,2,9),true,(377337/1000000)⟩, ⟨areaIndex (0,2,7),true,(329331/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(334767/1000000)⟩, ⟨areaIndex (0,3,9),false,(709569/1000000)⟩, ⟨areaIndex (4,6,7),true,(146463/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(9833/62500)⟩, ⟨areaIndex (4,8,9),true,(213239/1000000)⟩, ⟨areaIndex (4,7,9),true,(32887/250000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 81,[16, 19, 11],⟨areaIndex (1,4,9),true,(412453/1000000)⟩⟩, .regular ⟨.polynomial 47,[431, 19, 426],⟨areaIndex (3,5,7),true,(352063/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[58, 41, 426],⟨areaIndex (3,5,9),false,(711753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,3,4, false⟩,[52, 449, 465, 482, 472, 459, 50],⟨areaIndex (3,4,6),true,(16359/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,4,5, false⟩,[53, 450, 466, 483, 7, 454, 32],⟨areaIndex (4,5,6),true,(413241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[419, 446, 50, 10, 420, 474],⟨areaIndex (0,3,7),false,(76367/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,4, false⟩,[420, 447, 51, 11, 420],⟨areaIndex (0,4,7),false,(229623/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[421, 448, 52, 12, 44, 452],⟨areaIndex (2,3,7),true,(120301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,5, true⟩,[422, 449, 53, 13, 420, 351, 442],⟨areaIndex (3,5,7),false,(132649/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, true⟩,[423, 450, 54, 14, 419, 407],⟨areaIndex (4,5,7),false,(541099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,4, true⟩,[423, 24, 471, 483, 46, 12],⟨areaIndex (0,4,6),true,(61269/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[424, 25, 472, 484, 17, 44],⟨areaIndex (0,5,6),true,(148871/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(148871/1000000)⟩, ⟨areaIndex (0,4,6),true,(61269/250000)⟩, ⟨areaIndex (4,5,7),false,(541099/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(132649/250000)⟩, ⟨areaIndex (2,3,7),true,(120301/1000000)⟩, ⟨areaIndex (0,4,7),false,(229623/500000)⟩,
   ⟨areaIndex (0,3,7),false,(76367/200000)⟩, ⟨areaIndex (4,5,6),true,(413241/1000000)⟩, ⟨areaIndex (3,4,6),true,(16359/125000)⟩,
   ⟨areaIndex (3,5,9),false,(711753/1000000)⟩, ⟨areaIndex (3,5,7),true,(352063/1000000)⟩, ⟨areaIndex (1,4,9),true,(412453/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[425, 26, 473, 485, 426, 36],⟨areaIndex (2,4,6),false,(520593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,3,9, false⟩,[426, 27, 474, 486, 20, 412],⟨areaIndex (3,6,9),false,(485471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,4,8, false⟩,[427, 28, 475, 487, 480, 44, 24],⟨areaIndex (4,6,8),true,(83377/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[61, 436, 475, 55, 432, 431],⟨areaIndex (0,1,7),false,(364131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[421, 11, 464, 465, 469, 63, 14],⟨areaIndex (3,6,7),true,(60601/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[59, 438, 36, 30, 473, 449, 448],⟨areaIndex (3,4,7),true,(10131/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[361, 448, 27, 461, 22, 25, 427],⟨areaIndex (0,8,9),false,(144323/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,4, true⟩,[351, 2, 34, 11, 55, 488, 8],⟨areaIndex (0,4,7),true,(318373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[352, 3, 35, 12, 50, 452, 5],⟨areaIndex (4,7,8),true,(17469/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[8, 29, 36, 462, 463, 452, 50],⟨areaIndex (3,7,9),true,(13957/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,9, true⟩,[19, 445, 302, 452, 22, 424],⟨areaIndex (1,8,9),false,(195347/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,5, true⟩,[9, 445, 1, 6, 491, 11, 56],⟨areaIndex (0,5,7),true,(263439/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(263439/1000000)⟩, ⟨areaIndex (1,8,9),false,(195347/250000)⟩, ⟨areaIndex (3,7,9),true,(13957/100000)⟩,
   ⟨areaIndex (4,7,8),true,(17469/100000)⟩, ⟨areaIndex (0,4,7),true,(318373/1000000)⟩, ⟨areaIndex (0,8,9),false,(144323/200000)⟩,
   ⟨areaIndex (3,4,7),true,(10131/100000)⟩, ⟨areaIndex (3,6,7),true,(60601/500000)⟩, ⟨areaIndex (0,1,7),false,(364131/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(83377/500000)⟩, ⟨areaIndex (3,6,9),false,(485471/1000000)⟩, ⟨areaIndex (2,4,6),false,(520593/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[10, 446, 2, 7, 51, 49, 56],⟨areaIndex (0,7,8),true,(42041/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,3,9, false⟩,[11, 447, 3, 8, 11],⟨areaIndex (3,7,9),false,(271269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[16, 451, 5, 452, 62, 32, 31],⟨areaIndex (0,2,8),true,(80539/200000)⟩⟩, .regular ⟨.polynomial 52,[489, 10],⟨areaIndex (0,2,3),true,(180263/250000)⟩⟩,
   .regular ⟨.polynomial 53,[490, 36],⟨areaIndex (0,2,4),true,(746313/1000000)⟩⟩, .regular ⟨.polynomial 54,[502, 17, 468],⟨areaIndex (0,2,5),true,(334871/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[42, 490, 8],⟨areaIndex (0,3,9),true,(58467/125000)⟩⟩, .regular ⟨.polynomial 4,[7, 491, 455],⟨areaIndex (0,5,9),true,(449439/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[7, 492, 453],⟨areaIndex (0,8,9),true,(79241/200000)⟩⟩, .regular ⟨.polynomial 89,[25, 48, 16],⟨areaIndex (2,3,6),true,(192417/500000)⟩⟩,
   .regular ⟨.polynomial 60,[475, 471, 13],⟨areaIndex (2,4,8),true,(36069/100000)⟩⟩, .regular ⟨.polynomial 62,[18, 13, 457],⟨areaIndex (3,6,9),true,(88443/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(88443/250000)⟩, ⟨areaIndex (2,4,8),true,(36069/100000)⟩, ⟨areaIndex (2,3,6),true,(192417/500000)⟩,
   ⟨areaIndex (0,8,9),true,(79241/200000)⟩, ⟨areaIndex (0,5,9),true,(449439/1000000)⟩, ⟨areaIndex (0,3,9),true,(58467/125000)⟩,
   ⟨areaIndex (0,2,5),true,(334871/1000000)⟩, ⟨areaIndex (0,2,4),true,(746313/1000000)⟩, ⟨areaIndex (0,2,3),true,(180263/250000)⟩,
   ⟨areaIndex (0,2,8),true,(80539/200000)⟩, ⟨areaIndex (3,7,9),false,(271269/1000000)⟩, ⟨areaIndex (0,7,8),true,(42041/200000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 63,[462, 15, 461],⟨areaIndex (4,5,7),true,(36069/100000)⟩⟩, .regular ⟨.polynomial 6,[9, 503, 10, 506, 451],⟨areaIndex (0,3,8),true,(147099/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[8, 499, 511, 6, 451],⟨areaIndex (0,5,6),true,(149169/1000000)⟩⟩, .regular ⟨.polynomial 65,[512, 6, 12, 500, 452],⟨areaIndex (0,6,8),true,(18993/125000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 482, 44, 485, 455],⟨areaIndex (2,4,9),true,(135101/1000000)⟩⟩, .regular ⟨.polynomial 66,[11, 483, 45, 485, 456],⟨areaIndex (2,5,9),true,(91467/250000)⟩⟩,
   .regular ⟨.polynomial 68,[510, 467, 18, 472, 33],⟨areaIndex (0,5,8),true,(3399/31250)⟩⟩, .regular ⟨.polynomial 90,[516, 7, 504, 9, 435],⟨areaIndex (0,3,6),true,(45343/200000)⟩⟩,
   .regular ⟨.polynomial 87,[522, 485, 49, 60, 37],⟨areaIndex (1,2,7),true,(168849/1000000)⟩⟩, .regular ⟨.polynomial 88,[523, 23, 505, 498, 39],⟨areaIndex (1,7,9),true,(15579/125000)⟩⟩,
   .regular ⟨.polynomial 19,[498, 471, 59, 476, 449],⟨areaIndex (3,7,8),true,(166231/1000000)⟩⟩, .regular ⟨.polynomial 83,[503, 520, 43, 528, 496, 19, 461],⟨areaIndex (1,3,6),true,(21413/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,3,6),true,(21413/200000)⟩, ⟨areaIndex (3,7,8),true,(166231/1000000)⟩, ⟨areaIndex (1,7,9),true,(15579/125000)⟩,
   ⟨areaIndex (1,2,7),true,(168849/1000000)⟩, ⟨areaIndex (0,3,6),true,(45343/200000)⟩, ⟨areaIndex (0,5,8),true,(3399/31250)⟩,
   ⟨areaIndex (2,5,9),true,(91467/250000)⟩, ⟨areaIndex (2,4,9),true,(135101/1000000)⟩, ⟨areaIndex (0,6,8),true,(18993/125000)⟩,
   ⟨areaIndex (0,5,6),true,(149169/1000000)⟩, ⟨areaIndex (0,3,8),true,(147099/1000000)⟩, ⟨areaIndex (4,5,7),true,(36069/100000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 20,[504, 53, 30, 529, 501, 19, 463],⟨areaIndex (1,4,7),true,(19613/125000)⟩⟩, .regular ⟨.polynomial 23,[522, 0, 511, 50, 54, 498, 468],⟨areaIndex (2,6,7),true,(143893/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[523, 49, 511, 51, 54, 499, 469],⟨areaIndex (2,6,9),true,(7689/40000)⟩⟩, .regular ⟨.polynomial 26,[494, 529, 13, 6, 24, 504, 466],⟨areaIndex (1,7,8),true,(56231/250000)⟩⟩,
   .regular ⟨.polynomial 74,[8, 493, 35, 23, 514, 497, 39],⟨areaIndex (0,3,7),true,(235409/1000000)⟩⟩, .regular ⟨.polynomial 84,[495, 33, 22, 494, 57, 35, 468],⟨areaIndex (4,7,9),true,(131837/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[312, 19, 12, 486, 496, 480, 397],⟨areaIndex (4,8,9),true,(213449/1000000)⟩⟩, .regular ⟨.polynomial 31,[27, 478, 497, 12, 59, 485, 62],⟨areaIndex (2,5,8),true,(19777/125000)⟩⟩,
   .regular ⟨.polynomial 33,[501, 518, 525, 6, 27, 39, 471],⟨areaIndex (4,6,7),true,(146649/1000000)⟩⟩, .regular ⟨.polynomial 78,[472, 61, 456],⟨areaIndex (0,3,9),false,(35401/50000)⟩⟩,
   .regular ⟨.polynomial 37,[531, 19, 497],⟨areaIndex (0,2,5),true,(335169/1000000)⟩⟩, .regular ⟨.polynomial 38,[532, 521, 9],⟨areaIndex (0,2,7),true,(329893/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(329893/1000000)⟩, ⟨areaIndex (0,2,5),true,(335169/1000000)⟩, ⟨areaIndex (0,3,9),false,(35401/50000)⟩,
   ⟨areaIndex (4,6,7),true,(146649/1000000)⟩, ⟨areaIndex (2,5,8),true,(19777/125000)⟩, ⟨areaIndex (4,8,9),true,(213449/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(131837/1000000)⟩, ⟨areaIndex (0,3,7),true,(235409/1000000)⟩, ⟨areaIndex (1,7,8),true,(56231/250000)⟩,
   ⟨areaIndex (2,6,9),true,(7689/40000)⟩, ⟨areaIndex (2,6,7),true,(143893/1000000)⟩, ⟨areaIndex (1,4,7),true,(19613/125000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 39,[533, 521, 9],⟨areaIndex (0,2,9),true,(15129/40000)⟩⟩, .regular ⟨.polynomial 79,[527, 18, 487],⟨areaIndex (0,4,5),true,(18423/62500)⟩⟩,
   .regular ⟨.polynomial 80,[42, 522, 8],⟨areaIndex (0,4,9),true,(54321/100000)⟩⟩, .regular ⟨.polynomial 44,[18, 14, 504],⟨areaIndex (1,2,4),true,(418753/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[16, 457, 50],⟨areaIndex (1,3,9),false,(621701/1000000)⟩⟩, .regular ⟨.polynomial 81,[16, 19, 11],⟨areaIndex (1,4,9),true,(413373/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[496, 19, 491],⟨areaIndex (3,5,7),true,(352231/1000000)⟩⟩, .regular ⟨.polynomial 86,[58, 41, 491],⟨areaIndex (3,5,9),false,(141773/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,3,4, false⟩,[52, 514, 530, 547, 537, 524, 50],⟨areaIndex (3,4,6),true,(16363/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,4,5, false⟩,[53, 515, 531, 548, 7, 519, 32],⟨areaIndex (4,5,6),true,(413569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[484, 511, 50, 10, 485, 539],⟨areaIndex (0,3,7),false,(381197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,4, false⟩,[485, 512, 51, 11, 485],⟨areaIndex (0,4,7),false,(114671/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(114671/250000)⟩, ⟨areaIndex (0,3,7),false,(381197/1000000)⟩, ⟨areaIndex (4,5,6),true,(413569/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(16363/125000)⟩, ⟨areaIndex (3,5,9),false,(141773/200000)⟩, ⟨areaIndex (3,5,7),true,(352231/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(413373/1000000)⟩, ⟨areaIndex (1,3,9),false,(621701/1000000)⟩, ⟨areaIndex (1,2,4),true,(418753/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(54321/100000)⟩, ⟨areaIndex (0,4,5),true,(18423/62500)⟩, ⟨areaIndex (0,2,9),true,(15129/40000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[486, 513, 52, 12, 44, 517],⟨areaIndex (2,3,7),true,(6019/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,5, true⟩,[487, 514, 53, 13, 485, 416, 507],⟨areaIndex (3,5,7),false,(529959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, true⟩,[488, 515, 54, 14, 484, 472],⟨areaIndex (4,5,7),false,(540537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,4, true⟩,[488, 24, 536, 548, 46, 12],⟨areaIndex (0,4,6),true,(30657/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[489, 25, 537, 549, 17, 44],⟨areaIndex (0,5,6),true,(74613/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[490, 26, 538, 550, 491, 36],⟨areaIndex (2,4,6),false,(104109/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,3,9, false⟩,[491, 27, 539, 551, 20, 477],⟨areaIndex (3,6,9),false,(15141/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,4,8, false⟩,[492, 28, 540, 552, 545, 44, 24],⟨areaIndex (4,6,8),true,(8341/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[61, 501, 540, 55, 497, 496],⟨areaIndex (0,1,7),false,(91011/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[486, 11, 529, 530, 534, 63, 14],⟨areaIndex (3,6,7),true,(121223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[59, 503, 36, 30, 538, 514, 513],⟨areaIndex (3,4,7),true,(101329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[426, 513, 27, 526, 22, 25, 492],⟨areaIndex (0,8,9),false,(360543/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(360543/500000)⟩, ⟨areaIndex (3,4,7),true,(101329/1000000)⟩, ⟨areaIndex (3,6,7),true,(121223/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(91011/250000)⟩, ⟨areaIndex (4,6,8),true,(8341/50000)⟩, ⟨areaIndex (3,6,9),false,(15141/31250)⟩,
   ⟨areaIndex (2,4,6),false,(104109/200000)⟩, ⟨areaIndex (0,5,6),true,(74613/500000)⟩, ⟨areaIndex (0,4,6),true,(30657/125000)⟩,
   ⟨areaIndex (4,5,7),false,(540537/1000000)⟩, ⟨areaIndex (3,5,7),false,(529959/1000000)⟩, ⟨areaIndex (2,3,7),true,(6019/50000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,6), 7,0,4, true⟩,[416, 2, 34, 11, 55, 553, 8],⟨areaIndex (0,4,7),true,(39817/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[417, 3, 35, 12, 50, 517, 5],⟨areaIndex (4,7,8),true,(174761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[8, 29, 36, 527, 528, 517, 50],⟨areaIndex (3,7,9),true,(139589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,9, true⟩,[19, 510, 367, 517, 22, 489],⟨areaIndex (1,8,9),false,(195121/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,5, true⟩,[9, 510, 1, 6, 556, 11, 56],⟨areaIndex (0,5,7),true,(264243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[10, 511, 2, 7, 51, 49, 56],⟨areaIndex (0,7,8),true,(10541/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,3,9, false⟩,[11, 512, 3, 8, 11],⟨areaIndex (3,7,9),false,(270289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[16, 516, 5, 517, 62, 32, 31],⟨areaIndex (0,2,8),true,(100811/250000)⟩⟩,
   .regular ⟨.polynomial 52,[554, 10],⟨areaIndex (0,2,3),true,(721073/1000000)⟩⟩, .regular ⟨.polynomial 53,[555, 36],⟨areaIndex (0,2,4),true,(746499/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[567, 17, 533],⟨areaIndex (0,2,5),true,(167613/500000)⟩⟩, .regular ⟨.polynomial 55,[42, 555, 8],⟨areaIndex (0,3,9),true,(233999/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(233999/500000)⟩, ⟨areaIndex (0,2,5),true,(167613/500000)⟩, ⟨areaIndex (0,2,4),true,(746499/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(721073/1000000)⟩, ⟨areaIndex (0,2,8),true,(100811/250000)⟩, ⟨areaIndex (3,7,9),false,(270289/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(10541/50000)⟩, ⟨areaIndex (0,5,7),true,(264243/1000000)⟩, ⟨areaIndex (1,8,9),false,(195121/250000)⟩,
   ⟨areaIndex (3,7,9),true,(139589/1000000)⟩, ⟨areaIndex (4,7,8),true,(174761/1000000)⟩, ⟨areaIndex (0,4,7),true,(39817/125000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 4,[7, 556, 520],⟨areaIndex (0,5,9),true,(450243/1000000)⟩⟩, .regular ⟨.polynomial 57,[7, 557, 518],⟨areaIndex (0,8,9),true,(19841/50000)⟩⟩,
   .regular ⟨.polynomial 89,[25, 48, 16],⟨areaIndex (2,3,6),true,(48187/125000)⟩⟩, .regular ⟨.polynomial 60,[540, 536, 13],⟨areaIndex (2,4,8),true,(360761/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[18, 13, 522],⟨areaIndex (3,6,9),true,(88453/250000)⟩⟩, .regular ⟨.polynomial 63,[527, 15, 526],⟨areaIndex (4,5,7),true,(360761/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 568, 10, 571, 516],⟨areaIndex (0,3,8),true,(147199/1000000)⟩⟩, .regular ⟨.polynomial 8,[8, 564, 576, 6, 516],⟨areaIndex (0,5,6),true,(149389/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[577, 6, 12, 565, 517],⟨areaIndex (0,6,8),true,(30433/200000)⟩⟩, .regular ⟨.polynomial 14,[11, 547, 44, 550, 520],⟨areaIndex (2,4,9),true,(67623/500000)⟩⟩,
   .regular ⟨.polynomial 66,[11, 548, 45, 550, 521],⟨areaIndex (2,5,9),true,(366681/1000000)⟩⟩, .regular ⟨.polynomial 68,[575, 532, 18, 537, 33],⟨areaIndex (0,5,8),true,(1363/12500)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(1363/12500)⟩, ⟨areaIndex (2,5,9),true,(366681/1000000)⟩, ⟨areaIndex (2,4,9),true,(67623/500000)⟩,
   ⟨areaIndex (0,6,8),true,(30433/200000)⟩, ⟨areaIndex (0,5,6),true,(149389/1000000)⟩, ⟨areaIndex (0,3,8),true,(147199/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(360761/1000000)⟩, ⟨areaIndex (3,6,9),true,(88453/250000)⟩, ⟨areaIndex (2,4,8),true,(360761/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(48187/125000)⟩, ⟨areaIndex (0,8,9),true,(19841/50000)⟩, ⟨areaIndex (0,5,9),true,(450243/1000000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 90,[581, 7, 569, 9, 500],⟨areaIndex (0,3,6),true,(226931/1000000)⟩⟩, .regular ⟨.polynomial 87,[587, 550, 49, 60, 37],⟨areaIndex (1,2,7),true,(21177/125000)⟩⟩,
   .regular ⟨.polynomial 88,[588, 23, 570, 563, 39],⟨areaIndex (1,7,9),true,(62427/500000)⟩⟩, .regular ⟨.polynomial 91,[51, 28, 58, 552, 39],⟨areaIndex (2,3,7),true,(120607/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[564, 537, 60, 542, 515],⟨areaIndex (3,7,8),true,(83161/500000)⟩⟩, .regular ⟨.polynomial 83,[569, 586, 44, 594, 562, 20, 527],⟨areaIndex (1,3,6),true,(107071/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[570, 54, 31, 595, 567, 20, 529],⟨areaIndex (1,4,7),true,(31407/200000)⟩⟩, .regular ⟨.polynomial 23,[588, 0, 577, 51, 55, 564, 534],⟨areaIndex (2,6,7),true,(144201/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[589, 50, 577, 52, 55, 565, 535],⟨areaIndex (2,6,9),true,(19271/100000)⟩⟩, .regular ⟨.polynomial 26,[560, 595, 14, 7, 25, 570, 532],⟨areaIndex (1,7,8),true,(225103/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[9, 559, 36, 24, 580, 563, 40],⟨areaIndex (0,3,7),true,(235543/1000000)⟩⟩, .regular ⟨.polynomial 84,[561, 34, 23, 560, 58, 36, 534],⟨areaIndex (4,7,9),true,(131999/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(131999/1000000)⟩, ⟨areaIndex (0,3,7),true,(235543/1000000)⟩, ⟨areaIndex (1,7,8),true,(225103/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(19271/100000)⟩, ⟨areaIndex (2,6,7),true,(144201/1000000)⟩, ⟨areaIndex (1,4,7),true,(31407/200000)⟩,
   ⟨areaIndex (1,3,6),true,(107071/1000000)⟩, ⟨areaIndex (3,7,8),true,(83161/500000)⟩, ⟨areaIndex (2,3,7),true,(120607/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(62427/500000)⟩, ⟨areaIndex (1,2,7),true,(21177/125000)⟩, ⟨areaIndex (0,3,6),true,(226931/1000000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 77,[378, 20, 13, 552, 562, 546, 463],⟨areaIndex (4,8,9),true,(42713/200000)⟩⟩, .regular ⟨.polynomial 31,[28, 544, 563, 13, 60, 551, 63],⟨areaIndex (2,5,8),true,(158717/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[567, 584, 591, 6, 28, 40, 537],⟨areaIndex (4,6,7),true,(146751/1000000)⟩⟩, .regular ⟨.polynomial 78,[538, 62, 522],⟨areaIndex (0,3,9),false,(176783/250000)⟩⟩,
   .regular ⟨.polynomial 37,[597, 20, 563],⟨areaIndex (0,2,5),true,(335389/1000000)⟩⟩, .regular ⟨.polynomial 38,[598, 587, 9],⟨areaIndex (0,2,7),true,(330201/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[599, 587, 9],⟨areaIndex (0,2,9),true,(37871/100000)⟩⟩, .regular ⟨.polynomial 79,[593, 19, 553],⟨areaIndex (0,4,5),true,(922/3125)⟩⟩,
   .regular ⟨.polynomial 80,[43, 588, 8],⟨areaIndex (0,4,9),true,(108707/200000)⟩⟩, .regular ⟨.polynomial 44,[19, 14, 570],⟨areaIndex (1,2,4),true,(419451/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[16, 523, 51],⟨areaIndex (1,3,9),false,(9699/15625)⟩⟩, .regular ⟨.polynomial 81,[16, 20, 11],⟨areaIndex (1,4,9),true,(6467/15625)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(6467/15625)⟩, ⟨areaIndex (1,3,9),false,(9699/15625)⟩, ⟨areaIndex (1,2,4),true,(419451/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(108707/200000)⟩, ⟨areaIndex (0,4,5),true,(922/3125)⟩, ⟨areaIndex (0,2,9),true,(37871/100000)⟩,
   ⟨areaIndex (0,2,7),true,(330201/1000000)⟩, ⟨areaIndex (0,2,5),true,(335389/1000000)⟩, ⟨areaIndex (0,3,9),false,(176783/250000)⟩,
   ⟨areaIndex (4,6,7),true,(146751/1000000)⟩, ⟨areaIndex (2,5,8),true,(158717/1000000)⟩, ⟨areaIndex (4,8,9),true,(42713/200000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 47,[562, 19, 557],⟨areaIndex (3,5,7),true,(176161/500000)⟩⟩, .regular ⟨.polynomial 86,[59, 42, 557],⟨areaIndex (3,5,9),false,(44203/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,3,4, false⟩,[53, 580, 596, 613, 603, 590, 51],⟨areaIndex (3,4,6),true,(3273/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,4,5, false⟩,[54, 581, 597, 614, 7, 585, 33],⟨areaIndex (4,5,6),true,(413749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[550, 577, 51, 10, 551, 605],⟨areaIndex (0,3,7),false,(23803/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,4, false⟩,[551, 578, 52, 11, 551],⟨areaIndex (0,4,7),false,(57297/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,5, true⟩,[552, 579, 53, 12, 550, 481, 572],⟨areaIndex (3,5,7),false,(529609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, true⟩,[553, 580, 54, 13, 549, 537],⟨areaIndex (4,5,7),false,(540229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,4, true⟩,[553, 23, 601, 613, 46, 11],⟨areaIndex (0,4,6),true,(122677/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[554, 24, 602, 614, 16, 44],⟨areaIndex (0,5,6),true,(7471/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[555, 25, 603, 615, 556, 36],⟨areaIndex (2,4,6),false,(520517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,3,9, false⟩,[556, 26, 604, 616, 19, 542],⟨areaIndex (3,6,9),false,(483961/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,6,9),false,(483961/1000000)⟩, ⟨areaIndex (2,4,6),false,(520517/1000000)⟩, ⟨areaIndex (0,5,6),true,(7471/50000)⟩,
   ⟨areaIndex (0,4,6),true,(122677/500000)⟩, ⟨areaIndex (4,5,7),false,(540229/1000000)⟩, ⟨areaIndex (3,5,7),false,(529609/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(57297/125000)⟩, ⟨areaIndex (0,3,7),false,(23803/62500)⟩, ⟨areaIndex (4,5,6),true,(413749/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(3273/25000)⟩, ⟨areaIndex (3,5,9),false,(44203/62500)⟩, ⟨areaIndex (3,5,7),true,(176161/500000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 6,4,8, false⟩,[557, 27, 605, 617, 610, 44, 23],⟨areaIndex (4,6,8),true,(20857/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[61, 566, 605, 55, 562, 561],⟨areaIndex (0,1,7),false,(90999/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[551, 10, 594, 595, 599, 63, 13],⟨areaIndex (3,6,7),true,(24247/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[59, 568, 36, 29, 603, 579, 578],⟨areaIndex (3,4,7),true,(101339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[491, 578, 26, 591, 21, 24, 557],⟨areaIndex (0,8,9),false,(360393/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,4, true⟩,[481, 2, 33, 37, 55, 618, 8],⟨areaIndex (0,4,7),true,(159329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[482, 3, 34, 38, 50, 582, 5],⟨areaIndex (4,7,8),true,(87413/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[8, 28, 35, 592, 593, 582, 50],⟨areaIndex (3,7,9),true,(69799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,9, true⟩,[18, 575, 432, 582, 21, 554],⟨areaIndex (1,8,9),false,(31199/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,5, true⟩,[9, 575, 1, 6, 621, 11, 56],⟨areaIndex (0,5,7),true,(264691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[10, 576, 2, 7, 51, 49, 56],⟨areaIndex (0,7,8),true,(105581/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[15, 580, 4, 581, 61, 30, 29],⟨areaIndex (0,2,8),true,(80709/200000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(80709/200000)⟩, ⟨areaIndex (0,7,8),true,(105581/500000)⟩, ⟨areaIndex (0,5,7),true,(264691/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(31199/40000)⟩, ⟨areaIndex (3,7,9),true,(69799/500000)⟩, ⟨areaIndex (4,7,8),true,(87413/500000)⟩,
   ⟨areaIndex (0,4,7),true,(159329/500000)⟩, ⟨areaIndex (0,8,9),false,(360393/500000)⟩, ⟨areaIndex (3,4,7),true,(101339/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(24247/200000)⟩, ⟨areaIndex (0,1,7),false,(90999/250000)⟩, ⟨areaIndex (4,6,8),true,(20857/125000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 52,[618, 9],⟨areaIndex (0,2,3),true,(144217/200000)⟩⟩, .regular ⟨.polynomial 53,[619, 34],⟨areaIndex (0,2,4),true,(746601/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[631, 16, 597],⟨areaIndex (0,2,5),true,(16771/50000)⟩⟩, .regular ⟨.polynomial 55,[40, 619, 7],⟨areaIndex (0,3,9),true,(468141/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 620, 584],⟨areaIndex (0,5,9),true,(450691/1000000)⟩⟩, .regular ⟨.polynomial 57,[6, 621, 582],⟨areaIndex (0,8,9),true,(198581/500000)⟩⟩,
   .regular ⟨.polynomial 89,[50, 46, 15],⟨areaIndex (2,3,6),true,(386043/1000000)⟩⟩, .regular ⟨.polynomial 60,[604, 600, 12],⟨areaIndex (2,4,8),true,(180413/500000)⟩⟩,
   .regular ⟨.polynomial 62,[17, 12, 586],⟨areaIndex (3,6,9),true,(353833/1000000)⟩⟩, .regular ⟨.polynomial 63,[591, 14, 590],⟨areaIndex (4,5,7),true,(180413/500000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 632, 10, 635, 580],⟨areaIndex (0,3,8),true,(147253/1000000)⟩⟩, .regular ⟨.polynomial 8,[8, 628, 640, 6, 580],⟨areaIndex (0,5,6),true,(149511/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(149511/1000000)⟩, ⟨areaIndex (0,3,8),true,(147253/1000000)⟩, ⟨areaIndex (4,5,7),true,(180413/500000)⟩,
   ⟨areaIndex (3,6,9),true,(353833/1000000)⟩, ⟨areaIndex (2,4,8),true,(180413/500000)⟩, ⟨areaIndex (2,3,6),true,(386043/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(198581/500000)⟩, ⟨areaIndex (0,5,9),true,(450691/1000000)⟩, ⟨areaIndex (0,3,9),true,(468141/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(16771/50000)⟩, ⟨areaIndex (0,2,4),true,(746601/1000000)⟩, ⟨areaIndex (0,2,3),true,(144217/200000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 65,[641, 6, 12, 629, 581],⟨areaIndex (0,6,8),true,(4759/31250)⟩⟩, .regular ⟨.polynomial 14,[11, 611, 42, 614, 584],⟨areaIndex (2,4,9),true,(67663/500000)⟩⟩,
   .regular ⟨.polynomial 66,[11, 612, 43, 614, 585],⟨areaIndex (2,5,9),true,(2937/8000)⟩⟩, .regular ⟨.polynomial 68,[639, 596, 17, 601, 32],⟨areaIndex (0,5,8),true,(109191/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[645, 7, 633, 9, 564],⟨areaIndex (0,3,6),true,(45421/200000)⟩⟩, .regular ⟨.polynomial 87,[651, 614, 47, 58, 35],⟨areaIndex (1,2,7),true,(169729/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[652, 22, 634, 627, 37],⟨areaIndex (1,7,9),true,(4999/40000)⟩⟩, .regular ⟨.polynomial 91,[49, 27, 56, 616, 37],⟨areaIndex (2,3,7),true,(120791/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[628, 601, 58, 606, 579],⟨areaIndex (3,7,8),true,(41593/250000)⟩⟩, .regular ⟨.polynomial 83,[633, 650, 42, 658, 626, 20, 591],⟨areaIndex (1,3,6),true,(53537/500000)⟩⟩,
   .regular ⟨.polynomial 20,[634, 52, 30, 659, 631, 20, 593],⟨areaIndex (1,4,7),true,(157107/1000000)⟩⟩, .regular ⟨.polynomial 23,[652, 0, 641, 49, 53, 628, 598],⟨areaIndex (2,6,7),true,(144373/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(144373/1000000)⟩, ⟨areaIndex (1,4,7),true,(157107/1000000)⟩, ⟨areaIndex (1,3,6),true,(53537/500000)⟩,
   ⟨areaIndex (3,7,8),true,(41593/250000)⟩, ⟨areaIndex (2,3,7),true,(120791/1000000)⟩, ⟨areaIndex (1,7,9),true,(4999/40000)⟩,
   ⟨areaIndex (1,2,7),true,(169729/1000000)⟩, ⟨areaIndex (0,3,6),true,(45421/200000)⟩, ⟨areaIndex (0,5,8),true,(109191/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(2937/8000)⟩, ⟨areaIndex (2,4,9),true,(67663/500000)⟩, ⟨areaIndex (0,6,8),true,(4759/31250)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 24,[653, 48, 641, 50, 53, 629, 599],⟨areaIndex (2,6,9),true,(192981/1000000)⟩⟩, .regular ⟨.polynomial 26,[624, 659, 14, 7, 25, 634, 596],⟨areaIndex (1,7,8),true,(225201/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[9, 623, 35, 24, 644, 627, 39],⟨areaIndex (0,3,7),true,(235627/1000000)⟩⟩, .regular ⟨.polynomial 84,[625, 33, 23, 624, 56, 35, 598],⟨areaIndex (4,7,9),true,(132091/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[442, 20, 13, 616, 626, 610, 527],⟨areaIndex (4,8,9),true,(213641/1000000)⟩⟩, .regular ⟨.polynomial 33,[630, 647, 654, 5, 27, 38, 600],⟨areaIndex (4,6,7),true,(18351/125000)⟩⟩,
   .regular ⟨.polynomial 92,[665, 13, 8],⟨areaIndex (0,1,3),true,(427179/1000000)⟩⟩, .regular ⟨.polynomial 78,[602, 60, 586],⟨areaIndex (0,3,9),false,(706647/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[661, 20, 627],⟨areaIndex (0,2,5),true,(335511/1000000)⟩⟩, .regular ⟨.polynomial 38,[662, 651, 9],⟨areaIndex (0,2,7),true,(330373/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[663, 651, 9],⟨areaIndex (0,2,9),true,(378981/1000000)⟩⟩, .regular ⟨.polynomial 79,[657, 19, 617],⟨areaIndex (0,4,5),true,(295191/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(295191/1000000)⟩, ⟨areaIndex (0,2,9),true,(378981/1000000)⟩, ⟨areaIndex (0,2,7),true,(330373/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(335511/1000000)⟩, ⟨areaIndex (0,3,9),false,(706647/1000000)⟩, ⟨areaIndex (0,1,3),true,(427179/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(18351/125000)⟩, ⟨areaIndex (4,8,9),true,(213641/1000000)⟩, ⟨areaIndex (4,7,9),true,(132091/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(235627/1000000)⟩, ⟨areaIndex (1,7,8),true,(225201/1000000)⟩, ⟨areaIndex (2,6,9),true,(192981/1000000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 80,[42, 652, 8],⟨areaIndex (0,4,9),true,(543749/1000000)⟩⟩, .regular ⟨.polynomial 44,[19, 14, 634],⟨areaIndex (1,2,4),true,(104959/250000)⟩⟩,
   .regular ⟨.polynomial 81,[15, 19, 10],⟨areaIndex (1,4,9),true,(414173/1000000)⟩⟩, .regular ⟨.polynomial 47,[625, 18, 620],⟨areaIndex (3,5,7),true,(88093/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,3,4, false⟩,[50, 642, 658, 675, 665, 652, 48],⟨areaIndex (3,4,6),true,(130929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,4,5, false⟩,[51, 643, 659, 676, 5, 647, 31],⟨areaIndex (4,5,6),true,(82771/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[612, 639, 48, 8, 613, 667],⟨areaIndex (0,3,7),false,(380653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,4, false⟩,[613, 640, 49, 9, 613],⟨areaIndex (0,4,7),false,(114551/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,5, true⟩,[614, 641, 50, 10, 612, 543, 634],⟨areaIndex (3,5,7),false,(264707/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, true⟩,[615, 642, 51, 11, 611, 599],⟨areaIndex (4,5,7),false,(540057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,4, true⟩,[615, 21, 663, 675, 44, 9],⟨areaIndex (0,4,6),true,(122707/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[616, 22, 664, 676, 14, 42],⟨areaIndex (0,5,6),true,(149529/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(149529/1000000)⟩, ⟨areaIndex (0,4,6),true,(122707/500000)⟩, ⟨areaIndex (4,5,7),false,(540057/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(264707/500000)⟩, ⟨areaIndex (0,4,7),false,(114551/250000)⟩, ⟨areaIndex (0,3,7),false,(380653/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(82771/200000)⟩, ⟨areaIndex (3,4,6),true,(130929/1000000)⟩, ⟨areaIndex (3,5,7),true,(88093/250000)⟩,
   ⟨areaIndex (1,4,9),true,(414173/1000000)⟩, ⟨areaIndex (1,2,4),true,(104959/250000)⟩, ⟨areaIndex (0,4,9),true,(543749/1000000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[617, 23, 665, 677, 618, 34],⟨areaIndex (2,4,6),false,(260251/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,3,9, false⟩,[618, 24, 666, 678, 17, 604],⟨areaIndex (3,6,9),false,(483661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,4,8, false⟩,[619, 25, 667, 679, 672, 42, 21],⟨areaIndex (4,6,8),true,(166883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[58, 628, 667, 52, 624, 623],⟨areaIndex (0,1,7),false,(363969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[613, 10, 656, 657, 661, 60, 12],⟨areaIndex (3,6,7),true,(121241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[56, 630, 34, 27, 665, 641, 640],⟨areaIndex (3,4,7),true,(3167/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,4, true⟩,[542, 1, 30, 34, 52, 679, 7],⟨areaIndex (0,4,7),true,(318737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[543, 2, 31, 35, 47, 643, 4],⟨areaIndex (4,7,8),true,(87439/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[7, 26, 32, 653, 654, 643, 47],⟨areaIndex (3,7,9),true,(139603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,5, true⟩,[7, 635, 0, 4, 681, 9, 52],⟨areaIndex (0,5,7),true,(264939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[8, 636, 1, 5, 47, 45, 52],⟨areaIndex (0,7,8),true,(211351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[13, 640, 3, 641, 57, 26, 25],⟨areaIndex (0,2,8),true,(6308/15625)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(6308/15625)⟩, ⟨areaIndex (0,7,8),true,(211351/1000000)⟩, ⟨areaIndex (0,5,7),true,(264939/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(139603/1000000)⟩, ⟨areaIndex (4,7,8),true,(87439/500000)⟩, ⟨areaIndex (0,4,7),true,(318737/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(3167/31250)⟩, ⟨areaIndex (3,6,7),true,(121241/1000000)⟩, ⟨areaIndex (0,1,7),false,(363969/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(166883/1000000)⟩, ⟨areaIndex (3,6,9),false,(483661/1000000)⟩, ⟨areaIndex (2,4,6),false,(260251/500000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 52,[678, 7],⟨areaIndex (0,2,3),true,(721091/1000000)⟩⟩, .regular ⟨.polynomial 53,[679, 31],⟨areaIndex (0,2,4),true,(373329/500000)⟩⟩,
   .regular ⟨.polynomial 54,[691, 14, 657],⟨areaIndex (0,2,5),true,(335529/1000000)⟩⟩, .regular ⟨.polynomial 55,[36, 679, 6],⟨areaIndex (0,3,9),true,(46823/100000)⟩⟩,
   .regular ⟨.polynomial 56,[9, 680, 36],⟨areaIndex (0,4,9),true,(135957/250000)⟩⟩, .regular ⟨.polynomial 4,[7, 681, 645],⟨areaIndex (0,5,9),true,(450939/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[7, 682, 643],⟨areaIndex (0,8,9),true,(397351/1000000)⟩⟩, .regular ⟨.polynomial 59,[676, 48, 10],⟨areaIndex (1,3,9),true,(178789/500000)⟩⟩,
   .regular ⟨.polynomial 89,[48, 44, 15],⟨areaIndex (2,3,6),true,(77281/200000)⟩⟩, .regular ⟨.polynomial 62,[16, 12, 647],⟨areaIndex (3,6,9),true,(88461/250000)⟩⟩,
   .regular ⟨.polynomial 63,[652, 14, 651],⟨areaIndex (4,5,7),true,(180439/500000)⟩⟩, .regular ⟨.polynomial 7,[9, 688, 700, 6, 640],⟨areaIndex (0,4,6),true,(767/3125)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(767/3125)⟩, ⟨areaIndex (4,5,7),true,(180439/500000)⟩, ⟨areaIndex (3,6,9),true,(88461/250000)⟩,
   ⟨areaIndex (2,3,6),true,(77281/200000)⟩, ⟨areaIndex (1,3,9),true,(178789/500000)⟩, ⟨areaIndex (0,8,9),true,(397351/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(450939/1000000)⟩, ⟨areaIndex (0,4,9),true,(135957/250000)⟩, ⟨areaIndex (0,3,9),true,(46823/100000)⟩,
   ⟨areaIndex (0,2,5),true,(335529/1000000)⟩, ⟨areaIndex (0,2,4),true,(373329/500000)⟩, ⟨areaIndex (0,2,3),true,(721091/1000000)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 8,[9, 689, 701, 6, 641],⟨areaIndex (0,5,6),true,(149579/1000000)⟩⟩, .regular ⟨.polynomial 65,[702, 6, 13, 690, 642],⟨areaIndex (0,6,8),true,(30471/200000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 672, 39, 675, 645],⟨areaIndex (2,4,9),true,(13537/100000)⟩⟩, .regular ⟨.polynomial 68,[699, 656, 17, 661, 30],⟨areaIndex (0,5,8),true,(4371/40000)⟩⟩,
   .regular ⟨.polynomial 90,[705, 6, 693, 7, 624],⟨areaIndex (0,3,6),true,(11361/50000)⟩⟩, .regular ⟨.polynomial 87,[711, 674, 43, 54, 33],⟨areaIndex (1,2,7),true,(10619/62500)⟩⟩,
   .regular ⟨.polynomial 88,[712, 21, 694, 687, 35],⟨areaIndex (1,7,9),true,(125043/1000000)⟩⟩, .regular ⟨.polynomial 91,[45, 25, 52, 676, 35],⟨areaIndex (2,3,7),true,(24179/200000)⟩⟩,
   .regular ⟨.polynomial 19,[688, 661, 54, 666, 639],⟨areaIndex (3,7,8),true,(104/625)⟩⟩, .regular ⟨.polynomial 83,[693, 710, 40, 718, 686, 20, 651],⟨areaIndex (1,3,6),true,(4283/40000)⟩⟩,
   .regular ⟨.polynomial 20,[694, 48, 28, 719, 691, 20, 653],⟨areaIndex (1,4,7),true,(157147/1000000)⟩⟩, .regular ⟨.polynomial 93,[1, 48, 13, 720, 15, 712, 654],⟨areaIndex (1,6,9),true,(126397/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(126397/1000000)⟩, ⟨areaIndex (1,4,7),true,(157147/1000000)⟩, ⟨areaIndex (1,3,6),true,(4283/40000)⟩,
   ⟨areaIndex (3,7,8),true,(104/625)⟩, ⟨areaIndex (2,3,7),true,(24179/200000)⟩, ⟨areaIndex (1,7,9),true,(125043/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(10619/62500)⟩, ⟨areaIndex (0,3,6),true,(11361/50000)⟩, ⟨areaIndex (0,5,8),true,(4371/40000)⟩,
   ⟨areaIndex (2,4,9),true,(13537/100000)⟩, ⟨areaIndex (0,6,8),true,(30471/200000)⟩, ⟨areaIndex (0,5,6),true,(149579/1000000)⟩] ++ state51

theorem steps52_checked : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 23,[713, 1, 702, 46, 50, 689, 659],⟨areaIndex (2,6,7),true,(36117/250000)⟩⟩, .regular ⟨.polynomial 24,[714, 46, 702, 47, 50, 690, 660],⟨areaIndex (2,6,9),true,(19313/100000)⟩⟩,
   .regular ⟨.polynomial 74,[9, 683, 33, 24, 704, 687, 37],⟨areaIndex (0,3,7),true,(235677/1000000)⟩⟩, .regular ⟨.polynomial 84,[685, 32, 23, 684, 52, 33, 658],⟨areaIndex (4,7,9),true,(8259/62500)⟩⟩,
   .regular ⟨.polynomial 30,[57, 669, 697, 12, 722, 674, 45],⟨areaIndex (1,5,8),true,(199229/1000000)⟩⟩, .regular ⟨.polynomial 33,[690, 707, 714, 4, 27, 36, 660],⟨areaIndex (4,6,7),true,(146839/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[725, 18, 695],⟨areaIndex (0,1,4),true,(5393/12500)⟩⟩, .regular ⟨.polynomial 94,[726, 708, 7],⟨areaIndex (0,1,9),true,(312397/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[721, 19, 687],⟨areaIndex (0,2,5),true,(335579/1000000)⟩⟩, .regular ⟨.polynomial 38,[722, 711, 8],⟨areaIndex (0,2,7),true,(82617/250000)⟩⟩,
   .regular ⟨.polynomial 39,[723, 711, 8],⟨areaIndex (0,2,9),true,(37913/100000)⟩⟩, .regular ⟨.polynomial 40,[8, 711, 38],⟨areaIndex (0,3,9),true,(11707/25000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(11707/25000)⟩, ⟨areaIndex (0,2,9),true,(37913/100000)⟩, ⟨areaIndex (0,2,7),true,(82617/250000)⟩,
   ⟨areaIndex (0,2,5),true,(335579/1000000)⟩, ⟨areaIndex (0,1,9),true,(312397/1000000)⟩, ⟨areaIndex (0,1,4),true,(5393/12500)⟩,
   ⟨areaIndex (4,6,7),true,(146839/1000000)⟩, ⟨areaIndex (1,5,8),true,(199229/1000000)⟩, ⟨areaIndex (4,7,9),true,(8259/62500)⟩,
   ⟨areaIndex (0,3,7),true,(235677/1000000)⟩, ⟨areaIndex (2,6,9),true,(19313/100000)⟩, ⟨areaIndex (2,6,7),true,(36117/250000)⟩] ++ state52

theorem steps53_checked : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 79,[718, 20, 678],⟨areaIndex (0,4,5),true,(11811/40000)⟩⟩, .regular ⟨.polynomial 80,[42, 713, 9],⟨areaIndex (0,4,9),true,(543881/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[707, 19, 41],⟨areaIndex (1,3,9),true,(178823/500000)⟩⟩, .regular ⟨.polynomial 47,[685, 18, 680],⟨areaIndex (3,5,7),true,(881/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,4,5, false⟩,[48, 702, 718, 735, 3, 706, 29],⟨areaIndex (4,5,6),true,(206959/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,5, true⟩,[671, 698, 46, 7, 669, 600, 691],⟨areaIndex (3,5,7),false,(529307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,4, true⟩,[671, 16, 719, 731, 40, 4],⟨areaIndex (0,4,6),true,(4909/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[672, 17, 720, 732, 10, 37],⟨areaIndex (0,5,6),true,(149589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[673, 18, 721, 733, 674, 29],⟨areaIndex (2,4,6),false,(260247/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[666, 4, 709, 710, 714, 51, 5],⟨areaIndex (3,6,7),true,(24249/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,2,3, true⟩,[594, 0, 21, 26, 594],⟨areaIndex (2,3,7),false,(239861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[2, 17, 22, 704, 705, 694, 37],⟨areaIndex (3,7,9),true,(69803/500000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(69803/500000)⟩, ⟨areaIndex (2,3,7),false,(239861/1000000)⟩, ⟨areaIndex (3,6,7),true,(24249/200000)⟩,
   ⟨areaIndex (2,4,6),false,(260247/500000)⟩, ⟨areaIndex (0,5,6),true,(149589/1000000)⟩, ⟨areaIndex (0,4,6),true,(4909/20000)⟩,
   ⟨areaIndex (3,5,7),false,(529307/1000000)⟩, ⟨areaIndex (4,5,6),true,(206959/500000)⟩, ⟨areaIndex (3,5,7),true,(881/2500)⟩,
   ⟨areaIndex (1,3,9),true,(178823/500000)⟩, ⟨areaIndex (0,4,9),true,(543881/1000000)⟩, ⟨areaIndex (0,4,5),true,(11811/40000)⟩] ++ state53

theorem steps54_checked : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,3, true⟩,[6, 689, 27, 694, 607, 1],⟨areaIndex (2,3,8),false,(315211/500000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(315211/500000)⟩] ++ state54

theorem steps55_checked : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(5393/12500)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(279/1000)⟩,
   ⟨areaIndex (0,1,9),true,(312397/1000000)⟩, ⟨areaIndex (0,2,3),true,(721091/1000000)⟩, ⟨areaIndex (0,2,4),true,(373329/500000)⟩,
   ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(82617/250000)⟩, ⟨areaIndex (0,2,9),true,(37913/100000)⟩,
   ⟨areaIndex (0,3,6),true,(11361/50000)⟩, ⟨areaIndex (0,3,7),true,(235677/1000000)⟩, ⟨areaIndex (0,3,9),true,(11707/25000)⟩,
   ⟨areaIndex (0,4,6),true,(4909/20000)⟩, ⟨areaIndex (0,5,6),true,(149589/1000000)⟩, ⟨areaIndex (0,6,8),true,(30471/200000)⟩,
   ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(10619/62500)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(178823/500000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(199229/1000000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (2,3,8),false,(315211/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(88461/250000)⟩, ⟨areaIndex (3,7,9),true,(69803/500000)⟩,
   ⟨areaIndex (4,5,6),true,(206959/500000)⟩, ⟨areaIndex (4,5,7),true,(180439/500000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hb46 := replayFast_sound hs hx hr hb45 steps45_checked
  have hb47 := replayFast_sound hs hx hr hb46 steps46_checked
  have hb48 := replayFast_sound hs hx hr hb47 steps47_checked
  have hb49 := replayFast_sound hs hx hr hb48 steps48_checked
  have hb50 := replayFast_sound hs hx hr hb49 steps49_checked
  have hb51 := replayFast_sound hs hx hr hb50 steps50_checked
  have hb52 := replayFast_sound hs hx hr hb51 steps51_checked
  have hb53 := replayFast_sound hs hx hr hb52 steps52_checked
  have hb54 := replayFast_sound hs hx hr hb53 steps53_checked
  have hb55 := replayFast_sound hs hx hr hb54 steps54_checked
  have hb56 := replayFast_sound hs hx hr hb55 steps55_checked
  have hsub : exported.all (state55.contains) = true := by decide +kernel
  intro e he
  exact hb56 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllmpmmpmpStage0
