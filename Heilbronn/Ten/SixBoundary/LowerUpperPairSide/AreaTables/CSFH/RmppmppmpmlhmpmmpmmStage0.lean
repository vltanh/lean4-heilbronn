module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLHmpmmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmpmmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(379167/1000000)), ((21139/200000),(201211/500000)), ((347/500),(881577/1000000)), ((736291/1000000),(907/1000)), ((347/500),(881577/1000000)), ((736291/1000000),(1)), ((136907/1000000),(282671/500000)), ((148487/1000000),(584579/1000000)), ((254873/500000),(788577/1000000)), ((117313/500000),(117717/200000)), ((679461/2000000),(557033/1000000)), ((313483/500000),(437703/500000)), ((418487/500000),(1)), ((119863/1000000),(10293/20000))]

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
   Bracket.fact (0,6,9) false, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (2,4,6) true, Bracket.fact (3,5,6) true, Bracket.fact (4,6,9) true,
   Bracket.fact (5,6,8) true, Bracket.fact (1,7,9) false, Bracket.fact (5,6,9) true,
   Bracket.fact (2,6,8) false, Bracket.fact (6,8,9) false, Bracket.fact (2,6,7) false,
   Bracket.fact (5,6,7) true, Bracket.fact (0,6,8) true, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true, Bracket.fact (3,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (4,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(1039445106843/2000000000000)⟩, ⟨areaIndex (3,5,9),false,(401149209/500000000)⟩, ⟨areaIndex (2,8,9),false,(18007961367/40000000000)⟩,
   ⟨areaIndex (2,5,9),false,(6631671/10000000)⟩, ⟨areaIndex (2,4,8),false,(1083693/2000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,9),false,(120431961/500000000)⟩, ⟨areaIndex (1,8,9),false,(1509655531387/2000000000000)⟩, ⟨areaIndex (1,5,9),false,(3794803727/4000000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (0,8,9),false,(755543/1000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,8),false,(490265353521/1000000000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,8),false,(146823979293/400000000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(14135499/31250000)⟩,
   ⟨areaIndex (0,2,9),false,(498605696691/1000000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(844492432641/1000000000000)⟩, ⟨areaIndex (0,1,7),false,(76655357151/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(3368329/10000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(279/1000)⟩,
   ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,6),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(736291/1000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(736291/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(347/500)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,8),true,(60662957541/500000000000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(155507567359/1000000000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (1039445106843/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (401149209/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (18007961367/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (6631671/10000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (1083693/2000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (1509655531387/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (3794803727/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (755543/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (490265353521/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) true false
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (146823979293/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (14135499/31250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (498605696691/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (76655357151/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (3368329/10000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (60662957541/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (155507567359/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,9) 6

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,8,9) 6

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (1,4,5) 6

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,2,4,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,3,4,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,3,4,6,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨0,3,5,6,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨0,3,6,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨3,0,4,8,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨4,0,3,8,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨8,0,2,7,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨9,0,1,2,8⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨9,0,1,5,6⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨9,0,3,4,8⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨9,0,3,5,7⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨9,0,3,6,7⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨9,0,3,7,8⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨9,0,6,7,8⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 0 9 1 3 4 6

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 0 9 2 3 4 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 1 3 0 5 7 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 1 3 5 6 7 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 1 6 0 3 4 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 2 7 0 3 4 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 3 9 0 2 4 5

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 4 5 0 2 3 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 4 8 0 3 5 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 5 9 2 4 7 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 6 7 1 3 4 5

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 7 8 0 3 4 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 7 8 1 2 5 9

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 7 9 1 4 5 6

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 8 9 0 1 3 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,1,3,6)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,1,4,6)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,3,5,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,4,5,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (1,2,3,7)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (2,3,6,7)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (2,4,7,8)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (2,5,7,9)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (3,5,7,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (3,5,8,9)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (3,6,7,9)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (4,6,7,9)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (5,6,7,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def terms55 : SignedPoly := [((1),[(0,1,4),(0,1,7)]), ((-1023/1000),[(0,1,4)]), ((-1023/1000),[(0,4,7)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 4) (c := 3) (d := 7) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms56 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms57 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation58 : Relation := .fan (2,4,8) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (3,6,9) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (4,5,6) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (6,8,9) 7

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 1 6 0 2 3 4

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 3 5 0 4 8 9

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 7 9 1 3 4 5

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 7 9 2 3 4 5

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .fan (4,6,9) 7

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 4 8 2 3 5 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (0,1,4) 6

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (1,2,3) 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .fan (2,3,6) 7

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .fan (2,4,6) 7

def clause72 : Clause := [(relation72.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   clause55_holds S hs,
   clause56_holds S hs,
   clause57_holds S hs,
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[18, 76, 69],⟨areaIndex (3,6,9),false,(601137/1000000)⟩⟩, .regular ⟨.polynomial 1,[75, 73, 35],⟨areaIndex (0,4,5),true,(12293/40000)⟩⟩,
   .regular ⟨.polynomial 2,[14, 72, 71],⟨areaIndex (6,8,9),false,(569543/1000000)⟩⟩, .regular ⟨.polynomial 3,[12, 62, 61],⟨areaIndex (4,5,6),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[91, 79, 90, 82, 28],⟨areaIndex (0,1,9),true,(107151/1000000)⟩⟩, .regular ⟨.polynomial 5,[86, 72, 26, 21, 20],⟨areaIndex (0,2,8),true,(67857/200000)⟩⟩,
   .regular ⟨.polynomial 6,[83, 77, 81, 4, 21],⟨areaIndex (0,3,5),true,(364949/1000000)⟩⟩, .regular ⟨.polynomial 7,[84, 76, 83, 80, 25],⟨areaIndex (0,4,6),true,(100369/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[85, 75, 83, 82, 23],⟨areaIndex (0,3,8),true,(195951/1000000)⟩⟩, .regular ⟨.polynomial 9,[2, 78, 85, 80, 27],⟨areaIndex (0,5,6),true,(62557/500000)⟩⟩,
   .regular ⟨.polynomial 10,[86, 77, 1, 79, 28],⟨areaIndex (0,6,8),true,(105147/1000000)⟩⟩, .regular ⟨.polynomial 11,[92, 56, 5, 62, 15],⟨areaIndex (0,2,7),true,(44337/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(44337/250000)⟩, ⟨areaIndex (0,6,8),true,(105147/1000000)⟩, ⟨areaIndex (0,5,6),true,(62557/500000)⟩,
   ⟨areaIndex (0,3,8),true,(195951/1000000)⟩, ⟨areaIndex (0,4,6),true,(100369/1000000)⟩, ⟨areaIndex (0,3,5),true,(364949/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(67857/200000)⟩, ⟨areaIndex (0,1,9),true,(107151/1000000)⟩, ⟨areaIndex (4,5,6),false,(695577/1000000)⟩,
   ⟨areaIndex (6,8,9),false,(569543/1000000)⟩, ⟨areaIndex (0,4,5),true,(12293/40000)⟩, ⟨areaIndex (3,6,9),false,(601137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[64, 57, 63, 60, 16],⟨areaIndex (2,5,7),true,(135077/1000000)⟩⟩, .regular ⟨.polynomial 13,[88, 67, 32, 19, 37],⟨areaIndex (3,5,9),true,(7081/20000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 52, 89, 53, 14],⟨areaIndex (0,3,4),true,(159249/1000000)⟩⟩, .regular ⟨.polynomial 15,[89, 53, 88, 54, 35],⟨areaIndex (4,8,9),true,(80903/500000)⟩⟩,
   .regular ⟨.polynomial 16,[70, 44, 63, 53, 17],⟨areaIndex (2,5,8),true,(117689/1000000)⟩⟩, .regular ⟨.polynomial 17,[11, 43, 84, 62, 19],⟨areaIndex (0,7,8),true,(213451/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 46, 85, 55, 18],⟨areaIndex (0,5,8),true,(159249/1000000)⟩⟩, .regular ⟨.polynomial 18,[33, 19, 10, 47, 86],⟨areaIndex (3,5,8),false,(85223/250000)⟩⟩,
   .regular ⟨.polynomial 19,[15, 63, 87, 84, 27],⟨areaIndex (0,2,9),true,(12511/100000)⟩⟩, .regular ⟨.polynomial 20,[16, 52, 90, 78, 34],⟨areaIndex (1,6,9),true,(53649/500000)⟩⟩,
   .regular ⟨.polynomial 21,[97, 6, 89, 60, 37],⟨areaIndex (3,8,9),true,(200917/1000000)⟩⟩, .regular ⟨.polynomial 22,[98, 52, 91, 9, 36],⟨areaIndex (3,7,9),true,(55371/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(55371/500000)⟩, ⟨areaIndex (3,8,9),true,(200917/1000000)⟩, ⟨areaIndex (1,6,9),true,(53649/500000)⟩,
   ⟨areaIndex (0,2,9),true,(12511/100000)⟩, ⟨areaIndex (3,5,8),false,(85223/250000)⟩, ⟨areaIndex (0,5,8),true,(159249/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(213451/1000000)⟩, ⟨areaIndex (2,5,8),true,(117689/1000000)⟩, ⟨areaIndex (4,8,9),true,(80903/500000)⟩,
   ⟨areaIndex (0,3,4),true,(159249/1000000)⟩, ⟨areaIndex (3,5,9),true,(7081/20000)⟩, ⟨areaIndex (2,5,7),true,(135077/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[99, 51, 93, 0, 23],⟨areaIndex (0,7,9),true,(124499/1000000)⟩⟩, .regular ⟨.polynomial 24,[100, 51, 0, 2, 37],⟨areaIndex (3,7,9),true,(118531/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[99, 55, 1, 59, 39],⟨areaIndex (4,7,9),true,(60489/500000)⟩⟩, .regular ⟨.polynomial 26,[96, 53, 94, 54, 24],⟨areaIndex (0,7,9),true,(32127/250000)⟩⟩,
   .regular ⟨.polynomial 27,[91, 97, 69, 23, 87, 103, 43],⟨areaIndex (1,3,6),true,(163/1600)⟩⟩, .regular ⟨.polynomial 28,[84, 96, 68, 8, 79, 104, 44],⟨areaIndex (2,3,8),true,(326593/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[59, 116, 2, 92, 101, 91, 40],⟨areaIndex (0,5,7),true,(3287/12500)⟩⟩, .regular ⟨.polynomial 30,[58, 93, 60, 2, 62, 92, 41],⟨areaIndex (5,6,7),true,(18449/125000)⟩⟩,
   .regular ⟨.polynomial 31,[17, 10, 70, 116, 107, 91, 47],⟨areaIndex (1,3,6),true,(25643/250000)⟩⟩, .regular ⟨.polynomial 32,[18, 77, 71, 21, 108, 84, 48],⟨areaIndex (2,3,7),true,(54449/500000)⟩⟩,
   .regular ⟨.polynomial 33,[86, 109, 114, 72, 51, 40, 57],⟨areaIndex (3,5,9),true,(363773/1000000)⟩⟩, .regular ⟨.polynomial 34,[110, 87, 14, 77, 41, 52, 59],⟨areaIndex (4,5,9),true,(362801/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(362801/1000000)⟩, ⟨areaIndex (3,5,9),true,(363773/1000000)⟩, ⟨areaIndex (2,3,7),true,(54449/500000)⟩,
   ⟨areaIndex (1,3,6),true,(25643/250000)⟩, ⟨areaIndex (5,6,7),true,(18449/125000)⟩, ⟨areaIndex (0,5,7),true,(3287/12500)⟩,
   ⟨areaIndex (2,3,8),true,(326593/1000000)⟩, ⟨areaIndex (1,3,6),true,(163/1600)⟩, ⟨areaIndex (0,7,9),true,(32127/250000)⟩,
   ⟨areaIndex (4,7,9),true,(60489/500000)⟩, ⟨areaIndex (3,7,9),true,(118531/1000000)⟩, ⟨areaIndex (0,7,9),true,(124499/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[1, 110, 107, 75, 111, 70, 55],⟨areaIndex (4,8,9),true,(185101/1000000)⟩⟩, .regular ⟨.polynomial 36,[88, 65, 82, 1, 87, 66, 40],⟨areaIndex (4,7,8),true,(20609/200000)⟩⟩,
   .regular ⟨.polynomial 37,[101, 6, 80, 94, 98, 74, 49],⟨areaIndex (4,6,7),true,(98211/1000000)⟩⟩, .regular ⟨.polynomial 38,[24, 65, 77, 21, 114, 1, 54],⟨areaIndex (3,7,8),true,(120633/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[106, 66, 97, 85, 104, 70, 43],⟨areaIndex (1,7,8),true,(149491/1000000)⟩⟩, .regular ⟨.polynomial 40,[101, 68, 99, 14, 100, 70, 37],⟨areaIndex (1,7,9),true,(60699/500000)⟩⟩,
   .regular ⟨.polynomial 41,[128, 68, 103, 109, 125, 19, 49],⟨areaIndex (0,3,7),true,(72317/500000)⟩⟩, .regular ⟨.polynomial 42,[127, 119, 10],⟨areaIndex (0,1,3),true,(72143/250000)⟩⟩,
   .regular ⟨.polynomial 43,[128, 36, 103],⟨areaIndex (0,1,4),true,(286369/1000000)⟩⟩, .regular ⟨.polynomial 44,[36, 26, 82],⟨areaIndex (0,3,5),true,(2241/5000)⟩⟩,
   .regular ⟨.polynomial 45,[120, 27, 80],⟨areaIndex (0,4,5),true,(345249/1000000)⟩⟩, .regular ⟨.polynomial 46,[112, 108, 13],⟨areaIndex (1,2,3),true,(147449/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(147449/500000)⟩, ⟨areaIndex (0,4,5),true,(345249/1000000)⟩, ⟨areaIndex (0,3,5),true,(2241/5000)⟩,
   ⟨areaIndex (0,1,4),true,(286369/1000000)⟩, ⟨areaIndex (0,1,3),true,(72143/250000)⟩, ⟨areaIndex (0,3,7),true,(72317/500000)⟩,
   ⟨areaIndex (1,7,9),true,(60699/500000)⟩, ⟨areaIndex (1,7,8),true,(149491/1000000)⟩, ⟨areaIndex (3,7,8),true,(120633/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(98211/1000000)⟩, ⟨areaIndex (4,7,8),true,(20609/200000)⟩, ⟨areaIndex (4,8,9),true,(185101/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[14, 94, 84],⟨areaIndex (2,3,6),true,(147449/500000)⟩⟩, .regular ⟨.polynomial 48,[100, 94, 11],⟨areaIndex (2,4,8),true,(57809/200000)⟩⟩,
   .regular ⟨.polynomial 49,[37, 94, 79],⟨areaIndex (2,5,9),true,(321077/1000000)⟩⟩, .regular ⟨.polynomial 50,[88, 11, 81],⟨areaIndex (3,5,7),true,(306633/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[89, 29, 80],⟨areaIndex (3,5,9),true,(386917/1000000)⟩⟩, .regular ⟨.polynomial 52,[89, 27, 80],⟨areaIndex (3,6,9),true,(304531/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[15, 27, 81],⟨areaIndex (4,6,9),true,(312189/1000000)⟩⟩, .regular ⟨.polynomial 54,[23, 84, 82],⟨areaIndex (5,6,9),true,(41699/125000)⟩⟩,
   .support 55 ⟨areaIndex (0,1,4), areaIndex (0,1,7), areaIndex (0,4,7), (1023/1000)⟩ [11, 81] ⟨areaIndex (0,4,7),true,(89539/500000)⟩, .regular ⟨.polynomial 56,[10],⟨areaIndex (0,2,5),true,(345249/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[100],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[83, 10, 135, 138, 133, 9, 98],⟨areaIndex (4,6,8),true,(114589/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(114589/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(345249/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(89539/500000)⟩, ⟨areaIndex (5,6,9),true,(41699/125000)⟩, ⟨areaIndex (4,6,9),true,(312189/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(304531/1000000)⟩, ⟨areaIndex (3,5,9),true,(386917/1000000)⟩, ⟨areaIndex (3,5,7),true,(306633/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(321077/1000000)⟩, ⟨areaIndex (2,4,8),true,(57809/200000)⟩, ⟨areaIndex (2,3,6),true,(147449/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[83, 111, 3, 48, 135, 113, 98],⟨areaIndex (3,7,9),true,(156401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[83, 110, 51, 140, 43, 106, 91],⟨areaIndex (6,7,8),true,(107437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 6,0,2, false⟩,[80, 8, 131, 138, 144, 41],⟨areaIndex (0,2,6),true,(96777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,0,5, true⟩,[81, 9, 132, 139, 17, 134],⟨areaIndex (0,5,6),true,(2699/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 6,1,2, false⟩,[82, 10, 133, 140, 151, 16, 128],⟨areaIndex (1,2,6),true,(58427/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,2,3, true⟩,[83, 11, 134, 141, 89, 118],⟨areaIndex (2,3,6),false,(19811/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 6,5,9, false⟩,[84, 12, 135, 142, 79, 13],⟨areaIndex (5,6,9),false,(39153/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[84, 101, 48, 141, 24, 107, 15],⟨areaIndex (3,7,8),true,(62397/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,3,4, false⟩,[81, 12, 137, 4, 53, 110, 106],⟨areaIndex (3,4,6),true,(118109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[82, 98, 41, 38, 154, 77],⟨areaIndex (1,5,7),false,(700111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[82, 96, 42, 52, 55, 109, 108],⟨areaIndex (3,4,7),true,(50577/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[81, 10, 29, 132, 130, 2, 16],⟨areaIndex (4,6,7),true,(126287/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(126287/1000000)⟩, ⟨areaIndex (3,4,7),true,(50577/500000)⟩, ⟨areaIndex (1,5,7),false,(700111/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(118109/1000000)⟩, ⟨areaIndex (3,7,8),true,(62397/500000)⟩, ⟨areaIndex (5,6,9),false,(39153/62500)⟩,
   ⟨areaIndex (2,3,6),false,(19811/31250)⟩, ⟨areaIndex (1,2,6),true,(58427/500000)⟩, ⟨areaIndex (0,5,6),true,(2699/20000)⟩,
   ⟨areaIndex (0,2,6),true,(96777/1000000)⟩, ⟨areaIndex (6,7,8),true,(107437/1000000)⟩, ⟨areaIndex (3,7,9),true,(156401/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[81, 107, 130, 131, 133, 1, 20],⟨areaIndex (3,6,7),true,(29099/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[3, 41, 129, 131, 137, 22, 117],⟨areaIndex (2,6,9),true,(3853/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[81, 100, 32, 33, 137, 113, 112],⟨areaIndex (3,4,7),true,(50811/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,6,9, true⟩,[16, 112, 58, 45, 1, 74, 8],⟨areaIndex (6,8,9),false,(546289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[10, 3, 122, 42, 26, 115, 16],⟨areaIndex (4,7,8),true,(132703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[81, 0, 122, 128, 129, 60],⟨areaIndex (2,5,7),true,(69657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[82, 1, 123, 129, 19, 120, 58],⟨areaIndex (3,5,7),false,(638201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[81, 105, 123, 124, 21, 60, 150],⟨areaIndex (0,5,7),true,(154069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 110, 12, 117, 134, 2],⟨areaIndex (2,5,8),true,(25519/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,2, false⟩,[80, 108, 20, 8, 163, 18, 60],⟨areaIndex (0,2,7),true,(194657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[81, 109, 21, 9, 73, 71, 149],⟨areaIndex (0,7,8),true,(58303/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,1,2, false⟩,[82, 110, 22, 10, 35, 18, 147],⟨areaIndex (1,2,7),true,(130441/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(130441/1000000)⟩, ⟨areaIndex (0,7,8),true,(58303/250000)⟩, ⟨areaIndex (0,2,7),true,(194657/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(25519/200000)⟩, ⟨areaIndex (0,5,7),true,(154069/500000)⟩, ⟨areaIndex (3,5,7),false,(638201/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(69657/500000)⟩, ⟨areaIndex (4,7,8),true,(132703/1000000)⟩, ⟨areaIndex (6,8,9),false,(546289/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(50811/500000)⟩, ⟨areaIndex (2,6,9),true,(3853/31250)⟩, ⟨areaIndex (3,6,7),true,(29099/250000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(6,9,8), 7,0,9, false⟩,[8, 110, 111, 22, 153, 151],⟨areaIndex (0,7,9),true,(66989/500000)⟩⟩, .regular ⟨.polynomial 58,[136, 130, 8],⟨areaIndex (2,4,8),true,(318703/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[13, 25, 113],⟨areaIndex (3,6,9),true,(365797/1000000)⟩⟩, .regular ⟨.polynomial 60,[121, 27, 119],⟨areaIndex (4,5,6),true,(300589/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[26, 115, 114],⟨areaIndex (6,8,9),true,(293437/1000000)⟩⟩, .regular ⟨.polynomial 4,[176, 164, 45, 68, 113],⟨areaIndex (0,1,9),true,(59589/500000)⟩⟩,
   .regular ⟨.polynomial 8,[75, 157, 165, 164, 105],⟨areaIndex (0,3,8),true,(198901/1000000)⟩⟩, .regular ⟨.polynomial 10,[167, 158, 0, 160, 109],⟨areaIndex (0,6,8),true,(21099/200000)⟩⟩,
   .regular ⟨.polynomial 12,[144, 137, 143, 11, 96],⟨areaIndex (2,5,7),true,(70507/500000)⟩⟩, .regular ⟨.polynomial 14,[2, 131, 168, 132, 93],⟨areaIndex (0,3,4),true,(159777/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[148, 124, 1, 131, 15],⟨areaIndex (2,5,8),true,(63921/500000)⟩⟩, .regular ⟨.polynomial 18,[4, 123, 162, 132, 95],⟨areaIndex (0,5,8),true,(159777/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(159777/1000000)⟩, ⟨areaIndex (2,5,8),true,(63921/500000)⟩, ⟨areaIndex (0,3,4),true,(159777/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(70507/500000)⟩, ⟨areaIndex (0,6,8),true,(21099/200000)⟩, ⟨areaIndex (0,3,8),true,(198901/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(59589/500000)⟩, ⟨areaIndex (6,8,9),true,(293437/1000000)⟩, ⟨areaIndex (4,5,6),true,(300589/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(365797/1000000)⟩, ⟨areaIndex (2,4,8),true,(318703/1000000)⟩, ⟨areaIndex (0,7,9),true,(66989/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 18,[110, 96, 5, 124, 163],⟨areaIndex (3,5,8),false,(21281/62500)⟩⟩, .regular ⟨.polynomial 19,[7, 140, 164, 161, 104],⟨areaIndex (0,2,9),true,(32389/250000)⟩⟩,
   .regular ⟨.polynomial 21,[173, 61, 165, 136, 113],⟨areaIndex (3,8,9),true,(109643/500000)⟩⟩, .regular ⟨.polynomial 27,[162, 168, 30, 9, 158, 174, 114],⟨areaIndex (1,3,6),true,(53273/500000)⟩⟩,
   .regular ⟨.polynomial 28,[155, 167, 139, 2, 14, 175, 115],⟨areaIndex (2,3,8),true,(358369/1000000)⟩⟩, .regular ⟨.polynomial 30,[128, 163, 130, 1, 45, 162, 111],⟨areaIndex (5,6,7),true,(77711/500000)⟩⟩,
   .regular ⟨.polynomial 63,[184, 161, 157, 186, 8, 37, 125],⟨areaIndex (1,3,6),true,(106883/1000000)⟩⟩, .regular ⟨.polynomial 32,[9, 147, 141, 21, 178, 154, 118],⟨areaIndex (2,3,7),true,(110783/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[178, 51, 171, 146, 177, 141, 123],⟨areaIndex (4,8,9),true,(187547/1000000)⟩⟩, .regular ⟨.polynomial 38,[11, 131, 143, 22, 180, 28, 120],⟨areaIndex (3,7,8),true,(146163/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[169, 135, 148, 64, 166, 45, 117],⟨areaIndex (4,7,9),true,(136329/1000000)⟩⟩, .regular ⟨.polynomial 40,[167, 134, 165, 0, 166, 136, 103],⟨areaIndex (1,7,9),true,(2469/20000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(2469/20000)⟩, ⟨areaIndex (4,7,9),true,(136329/1000000)⟩, ⟨areaIndex (3,7,8),true,(146163/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(187547/1000000)⟩, ⟨areaIndex (2,3,7),true,(110783/1000000)⟩, ⟨areaIndex (1,3,6),true,(106883/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(77711/500000)⟩, ⟨areaIndex (2,3,8),true,(358369/1000000)⟩, ⟨areaIndex (1,3,6),true,(53273/500000)⟩,
   ⟨areaIndex (3,8,9),true,(109643/500000)⟩, ⟨areaIndex (0,2,9),true,(32389/250000)⟩, ⟨areaIndex (3,5,8),false,(21281/62500)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 66,[163, 137, 150, 152, 160, 47, 49],⟨areaIndex (4,7,9),true,(2827/20000)⟩⟩, .regular ⟨.polynomial 42,[193, 185, 6],⟨areaIndex (0,1,3),true,(292883/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[19, 14, 147],⟨areaIndex (0,3,5),true,(225839/500000)⟩⟩, .regular ⟨.polynomial 45,[185, 15, 145],⟨areaIndex (0,4,5),true,(345777/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[28, 173, 8],⟨areaIndex (1,2,3),true,(20889/62500)⟩⟩, .regular ⟨.polynomial 47,[9, 159, 40],⟨areaIndex (2,3,6),true,(320179/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[21, 158, 143],⟨areaIndex (2,5,9),true,(163507/500000)⟩⟩, .regular ⟨.polynomial 50,[152, 9, 145],⟨areaIndex (3,5,7),true,(332163/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[153, 17, 144],⟨areaIndex (3,5,9),true,(202643/500000)⟩⟩, .regular ⟨.polynomial 53,[45, 8, 144],⟨areaIndex (4,6,9),true,(360637/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[16, 147, 145],⟨areaIndex (5,6,9),true,(170711/500000)⟩⟩, .regular ⟨.polynomial 56,[7],⟨areaIndex (0,2,5),true,(345777/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(345777/1000000)⟩, ⟨areaIndex (5,6,9),true,(170711/500000)⟩, ⟨areaIndex (4,6,9),true,(360637/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(202643/500000)⟩, ⟨areaIndex (3,5,7),true,(332163/1000000)⟩, ⟨areaIndex (2,5,9),true,(163507/500000)⟩,
   ⟨areaIndex (2,3,6),true,(320179/1000000)⟩, ⟨areaIndex (1,2,3),true,(20889/62500)⟩, ⟨areaIndex (0,4,5),true,(345777/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(225839/500000)⟩, ⟨areaIndex (0,1,3),true,(292883/1000000)⟩, ⟨areaIndex (4,7,9),true,(2827/20000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[144, 6, 196, 57, 194, 34, 159],⟨areaIndex (4,6,8),true,(23571/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[143, 170, 57, 58, 38, 166, 151],⟨areaIndex (6,7,8),true,(21961/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 6,0,2, false⟩,[140, 35, 191, 198, 204, 24],⟨areaIndex (0,2,6),true,(48651/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,0,5, true⟩,[141, 36, 192, 199, 12, 194],⟨areaIndex (0,5,6),true,(135361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 6,1,2, false⟩,[142, 37, 193, 200, 211, 11, 188],⟨areaIndex (1,2,6),true,(243/2000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,5,9, false⟩,[143, 38, 194, 201, 138, 8],⟨areaIndex (5,6,9),false,(624277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[139, 155, 41, 46, 211, 134],⟨areaIndex (1,5,7),false,(138843/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 6,3,4, false⟩,[139, 38, 196, 35, 33, 166, 165],⟨areaIndex (3,4,6),true,(59467/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[138, 67, 20, 189, 187, 0, 10],⟨areaIndex (4,6,7),true,(66453/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[138, 41, 187, 188, 190, 54, 13],⟨areaIndex (3,6,7),true,(119139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[3, 28, 186, 188, 194, 15, 174],⟨areaIndex (2,6,9),true,(124349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,6,9, true⟩,[72, 168, 36, 30, 0, 130, 5],⟨areaIndex (6,8,9),false,(108851/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (6,8,9),false,(108851/200000)⟩, ⟨areaIndex (2,6,9),true,(124349/1000000)⟩, ⟨areaIndex (3,6,7),true,(119139/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(66453/500000)⟩, ⟨areaIndex (3,4,6),true,(59467/500000)⟩, ⟨areaIndex (1,5,7),false,(138843/200000)⟩,
   ⟨areaIndex (5,6,9),false,(624277/1000000)⟩, ⟨areaIndex (1,2,6),true,(243/2000)⟩, ⟨areaIndex (0,5,6),true,(135361/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(48651/500000)⟩, ⟨areaIndex (6,7,8),true,(21961/200000)⟩, ⟨areaIndex (4,6,8),true,(23571/200000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[66, 2, 178, 28, 46, 171, 11],⟨areaIndex (4,7,8),true,(139759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[137, 0, 178, 184, 185, 38],⟨areaIndex (2,5,7),true,(141057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[138, 1, 179, 185, 75, 176, 37],⟨areaIndex (3,5,7),false,(638133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[137, 161, 179, 180, 15, 39, 206],⟨areaIndex (0,5,7),true,(308557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 166, 30, 173, 190, 2],⟨areaIndex (2,5,8),true,(63931/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,2, false⟩,[136, 164, 76, 7, 219, 14, 39],⟨areaIndex (0,2,7),true,(196007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[137, 165, 77, 8, 47, 46, 205],⟨areaIndex (0,7,8),true,(236581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,1,2, false⟩,[138, 166, 78, 9, 26, 14, 203],⟨areaIndex (1,2,7),true,(137733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(6,9,8), 7,0,9, false⟩,[8, 166, 167, 18, 209, 207],⟨areaIndex (0,7,9),true,(134479/1000000)⟩⟩, .regular ⟨.polynomial 58,[192, 186, 8],⟨areaIndex (2,4,8),true,(325759/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[12, 81, 169],⟨areaIndex (3,6,9),true,(18427/50000)⟩⟩, .regular ⟨.polynomial 60,[177, 22, 175],⟨areaIndex (4,5,6),true,(60771/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(60771/200000)⟩, ⟨areaIndex (3,6,9),true,(18427/50000)⟩, ⟨areaIndex (2,4,8),true,(325759/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(134479/1000000)⟩, ⟨areaIndex (1,2,7),true,(137733/1000000)⟩, ⟨areaIndex (0,7,8),true,(236581/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(196007/1000000)⟩, ⟨areaIndex (2,5,8),true,(63931/500000)⟩, ⟨areaIndex (0,5,7),true,(308557/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(638133/1000000)⟩, ⟨areaIndex (2,5,7),true,(141057/1000000)⟩, ⟨areaIndex (4,7,8),true,(139759/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 67,[15, 35, 171],⟨areaIndex (4,6,9),true,(45907/125000)⟩⟩, .regular ⟨.polynomial 61,[23, 172, 171],⟨areaIndex (6,8,9),true,(59161/200000)⟩⟩,
   .regular ⟨.polynomial 4,[233, 221, 36, 48, 170],⟨areaIndex (0,1,9),true,(60679/500000)⟩⟩, .regular ⟨.polynomial 8,[53, 214, 222, 221, 162],⟨areaIndex (0,3,8),true,(99659/500000)⟩⟩,
   .regular ⟨.polynomial 10,[224, 215, 0, 217, 166],⟨areaIndex (0,6,8),true,(21109/200000)⟩⟩, .regular ⟨.polynomial 12,[201, 194, 200, 12, 153],⟨areaIndex (2,5,7),true,(7053/50000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 188, 225, 189, 150],⟨areaIndex (0,3,4),true,(159851/1000000)⟩⟩, .regular ⟨.polynomial 62,[205, 181, 1, 188, 16],⟨areaIndex (2,5,8),true,(127863/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 180, 219, 189, 152],⟨areaIndex (0,5,8),true,(159851/1000000)⟩⟩, .regular ⟨.polynomial 18,[167, 153, 5, 181, 220],⟨areaIndex (3,5,8),false,(340441/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 197, 221, 218, 161],⟨areaIndex (0,2,9),true,(65181/500000)⟩⟩, .regular ⟨.polynomial 21,[230, 50, 222, 193, 170],⟨areaIndex (3,8,9),true,(44243/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(44243/200000)⟩, ⟨areaIndex (0,2,9),true,(65181/500000)⟩, ⟨areaIndex (3,5,8),false,(340441/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(159851/1000000)⟩, ⟨areaIndex (2,5,8),true,(127863/1000000)⟩, ⟨areaIndex (0,3,4),true,(159851/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(7053/50000)⟩, ⟨areaIndex (0,6,8),true,(21109/200000)⟩, ⟨areaIndex (0,3,8),true,(99659/500000)⟩,
   ⟨areaIndex (0,1,9),true,(60679/500000)⟩, ⟨areaIndex (6,8,9),true,(59161/200000)⟩, ⟨areaIndex (4,6,9),true,(45907/125000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 27,[219, 225, 28, 9, 215, 231, 171],⟨areaIndex (1,3,6),true,(13369/125000)⟩⟩, .regular ⟨.polynomial 28,[212, 224, 196, 2, 15, 232, 172],⟨areaIndex (2,3,8),true,(182009/500000)⟩⟩,
   .regular ⟨.polynomial 30,[185, 220, 187, 1, 39, 219, 168],⟨areaIndex (5,6,7),true,(15651/100000)⟩⟩, .regular ⟨.polynomial 63,[241, 218, 214, 243, 8, 34, 182],⟨areaIndex (1,3,6),true,(21547/200000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 204, 198, 22, 235, 211, 175],⟨areaIndex (2,3,7),true,(110933/1000000)⟩⟩, .regular ⟨.polynomial 64,[235, 44, 228, 203, 234, 198, 180],⟨areaIndex (4,8,9),true,(11843/62500)⟩⟩,
   .regular ⟨.polynomial 38,[11, 188, 200, 23, 237, 29, 177],⟨areaIndex (3,7,8),true,(152091/1000000)⟩⟩, .regular ⟨.polynomial 40,[223, 190, 221, 54, 222, 192, 159],⟨areaIndex (1,7,9),true,(62061/500000)⟩⟩,
   .regular ⟨.polynomial 42,[248, 240, 4],⟨areaIndex (0,1,3),true,(58747/200000)⟩⟩, .regular ⟨.polynomial 44,[17, 12, 202],⟨areaIndex (0,3,5),true,(452169/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[240, 13, 200],⟨areaIndex (0,4,5),true,(345851/1000000)⟩⟩, .regular ⟨.polynomial 46,[27, 228, 6],⟨areaIndex (1,2,3),true,(170833/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(170833/500000)⟩, ⟨areaIndex (0,4,5),true,(345851/1000000)⟩, ⟨areaIndex (0,3,5),true,(452169/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(58747/200000)⟩, ⟨areaIndex (1,7,9),true,(62061/500000)⟩, ⟨areaIndex (3,7,8),true,(152091/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(11843/62500)⟩, ⟨areaIndex (2,3,7),true,(110933/1000000)⟩, ⟨areaIndex (1,3,6),true,(21547/200000)⟩,
   ⟨areaIndex (5,6,7),true,(15651/100000)⟩, ⟨areaIndex (2,3,8),true,(182009/500000)⟩, ⟨areaIndex (1,3,6),true,(13369/125000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 47,[7, 214, 38],⟨areaIndex (2,3,6),true,(5048/15625)⟩⟩, .regular ⟨.polynomial 49,[19, 213, 198],⟨areaIndex (2,5,9),true,(16353/50000)⟩⟩,
   .regular ⟨.polynomial 50,[207, 7, 200],⟨areaIndex (3,5,7),true,(338091/1000000)⟩⟩, .regular ⟨.polynomial 51,[208, 15, 199],⟨areaIndex (3,5,9),true,(81443/200000)⟩⟩,
   .regular ⟨.polynomial 54,[13, 201, 199],⟨areaIndex (5,6,9),true,(34251/100000)⟩⟩, .regular ⟨.polynomial 56,[6],⟨areaIndex (0,2,5),true,(345851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[198, 5, 250, 51, 248, 32, 213],⟨areaIndex (4,6,8),true,(14829/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[197, 224, 51, 52, 36, 220, 205],⟨areaIndex (6,7,8),true,(110209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 6,0,2, false⟩,[194, 33, 245, 252, 258, 21],⟨areaIndex (0,2,6),true,(48699/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,0,5, true⟩,[195, 34, 246, 253, 11, 248],⟨areaIndex (0,5,6),true,(135419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 6,1,2, false⟩,[196, 35, 247, 254, 265, 10, 242],⟨areaIndex (1,2,6),true,(122379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,5,9, false⟩,[197, 36, 248, 255, 192, 7],⟨areaIndex (5,6,9),false,(624049/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,6,9),false,(624049/1000000)⟩, ⟨areaIndex (1,2,6),true,(122379/1000000)⟩, ⟨areaIndex (0,5,6),true,(135419/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(48699/500000)⟩, ⟨areaIndex (6,7,8),true,(110209/1000000)⟩, ⟨areaIndex (4,6,8),true,(14829/125000)⟩,
   ⟨areaIndex (0,2,5),true,(345851/1000000)⟩, ⟨areaIndex (5,6,9),true,(34251/100000)⟩, ⟨areaIndex (3,5,9),true,(81443/200000)⟩,
   ⟨areaIndex (3,5,7),true,(338091/1000000)⟩, ⟨areaIndex (2,5,9),true,(16353/50000)⟩, ⟨areaIndex (2,3,6),true,(5048/15625)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[193, 209, 39, 44, 265, 188],⟨areaIndex (1,5,7),false,(27747/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 6,3,4, false⟩,[193, 35, 250, 32, 30, 220, 219],⟨areaIndex (3,4,6),true,(119173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[192, 121, 18, 243, 241, 0, 37],⟨areaIndex (4,6,7),true,(133847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[192, 39, 241, 242, 244, 108, 12],⟨areaIndex (3,6,7),true,(29941/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[3, 25, 240, 242, 248, 14, 228],⟨areaIndex (2,6,9),true,(6219/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,6,9, true⟩,[126, 222, 33, 27, 0, 184, 5],⟨areaIndex (6,8,9),false,(544079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[120, 2, 232, 25, 44, 225, 11],⟨areaIndex (4,7,8),true,(141457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, false⟩,[192, 221, 35, 45, 209, 204],⟨areaIndex (0,5,8),false,(122299/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[192, 1, 233, 239, 129, 230, 34],⟨areaIndex (3,5,7),false,(159531/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[191, 215, 233, 234, 15, 36, 260],⟨areaIndex (0,5,7),true,(61723/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 220, 27, 227, 244, 40],⟨areaIndex (2,5,8),true,(15983/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,2, false⟩,[190, 218, 130, 7, 273, 14, 36],⟨areaIndex (0,2,7),true,(196263/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(196263/1000000)⟩, ⟨areaIndex (2,5,8),true,(15983/125000)⟩, ⟨areaIndex (0,5,7),true,(61723/200000)⟩,
   ⟨areaIndex (3,5,7),false,(159531/250000)⟩, ⟨areaIndex (0,5,8),false,(122299/250000)⟩, ⟨areaIndex (4,7,8),true,(141457/1000000)⟩,
   ⟨areaIndex (6,8,9),false,(544079/1000000)⟩, ⟨areaIndex (2,6,9),true,(6219/50000)⟩, ⟨areaIndex (3,6,7),true,(29941/250000)⟩,
   ⟨areaIndex (4,6,7),true,(133847/1000000)⟩, ⟨areaIndex (3,4,6),true,(119173/1000000)⟩, ⟨areaIndex (1,5,7),false,(27747/40000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[191, 219, 131, 8, 44, 43, 259],⟨areaIndex (0,7,8),true,(237289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,1,2, false⟩,[192, 220, 132, 9, 25, 14, 257],⟨areaIndex (1,2,7),true,(69557/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(6,9,8), 7,0,9, false⟩,[8, 220, 221, 18, 263, 261],⟨areaIndex (0,7,9),true,(67261/500000)⟩⟩, .regular ⟨.polynomial 58,[246, 240, 8],⟨areaIndex (2,4,8),true,(327457/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[12, 135, 223],⟨areaIndex (3,6,9),true,(73833/200000)⟩⟩, .regular ⟨.polynomial 60,[231, 22, 229],⟨areaIndex (4,5,6),true,(38079/125000)⟩⟩,
   .regular ⟨.polynomial 67,[15, 89, 225],⟨areaIndex (4,6,9),true,(368197/1000000)⟩⟩, .regular ⟨.polynomial 61,[23, 226, 225],⟨areaIndex (6,8,9),true,(296209/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[287, 275, 35, 45, 224],⟨areaIndex (0,1,9),true,(12177/100000)⟩⟩, .regular ⟨.polynomial 8,[50, 268, 276, 275, 216],⟨areaIndex (0,3,8),true,(12461/62500)⟩⟩,
   .regular ⟨.polynomial 10,[278, 269, 0, 271, 220],⟨areaIndex (0,6,8),true,(6597/62500)⟩⟩, .regular ⟨.polynomial 14,[1, 241, 278, 242, 203],⟨areaIndex (0,3,4),true,(79931/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(79931/500000)⟩, ⟨areaIndex (0,6,8),true,(6597/62500)⟩, ⟨areaIndex (0,3,8),true,(12461/62500)⟩,
   ⟨areaIndex (0,1,9),true,(12177/100000)⟩, ⟨areaIndex (6,8,9),true,(296209/1000000)⟩, ⟨areaIndex (4,6,9),true,(368197/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(38079/125000)⟩, ⟨areaIndex (3,6,9),true,(73833/200000)⟩, ⟨areaIndex (2,4,8),true,(327457/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(67261/500000)⟩, ⟨areaIndex (1,2,7),true,(69557/500000)⟩, ⟨areaIndex (0,7,8),true,(237289/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 18,[2, 232, 271, 241, 204],⟨areaIndex (0,5,8),true,(79931/500000)⟩⟩, .regular ⟨.polynomial 18,[17, 205, 3, 233, 272],⟨areaIndex (3,5,8),false,(21227/62500)⟩⟩,
   .regular ⟨.polynomial 19,[5, 249, 273, 270, 213],⟨areaIndex (0,2,9),true,(65257/500000)⟩⟩, .regular ⟨.polynomial 21,[282, 45, 274, 245, 222],⟨areaIndex (3,8,9),true,(44549/200000)⟩⟩,
   .regular ⟨.polynomial 28,[263, 275, 247, 1, 12, 283, 223],⟨areaIndex (2,3,8),true,(365373/1000000)⟩⟩, .regular ⟨.polynomial 30,[236, 271, 238, 49, 36, 270, 219],⟨areaIndex (5,6,7),true,(156757/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[292, 269, 265, 294, 6, 31, 233],⟨areaIndex (1,3,6),true,(13487/125000)⟩⟩, .regular ⟨.polynomial 32,[7, 255, 249, 19, 286, 262, 226],⟨areaIndex (2,3,7),true,(110961/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[40, 16, 42, 251, 265, 246, 153],⟨areaIndex (4,8,9),true,(190089/1000000)⟩⟩, .regular ⟨.polynomial 38,[9, 239, 251, 20, 288, 26, 228],⟨areaIndex (3,7,8),true,(30701/200000)⟩⟩,
   .regular ⟨.polynomial 42,[298, 290, 3],⟨areaIndex (0,1,3),true,(36737/125000)⟩⟩, .regular ⟨.polynomial 44,[13, 10, 252],⟨areaIndex (0,3,5),true,(226119/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(226119/500000)⟩, ⟨areaIndex (0,1,3),true,(36737/125000)⟩, ⟨areaIndex (3,7,8),true,(30701/200000)⟩,
   ⟨areaIndex (4,8,9),true,(190089/1000000)⟩, ⟨areaIndex (2,3,7),true,(110961/1000000)⟩, ⟨areaIndex (1,3,6),true,(13487/125000)⟩,
   ⟨areaIndex (5,6,7),true,(156757/1000000)⟩, ⟨areaIndex (2,3,8),true,(365373/1000000)⟩, ⟨areaIndex (3,8,9),true,(44549/200000)⟩,
   ⟨areaIndex (0,2,9),true,(65257/500000)⟩, ⟨areaIndex (3,5,8),false,(21227/62500)⟩, ⟨areaIndex (0,5,8),true,(79931/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 45,[290, 11, 250],⟨areaIndex (0,4,5),true,(172931/500000)⟩⟩, .regular ⟨.polynomial 46,[23, 278, 5],⟨areaIndex (1,2,3),true,(13723/40000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 264, 34],⟨areaIndex (2,3,6),true,(12949/40000)⟩⟩, .regular ⟨.polynomial 50,[256, 5, 249],⟨areaIndex (3,5,7),true,(67901/200000)⟩⟩,
   .regular ⟨.polynomial 51,[257, 12, 248],⟨areaIndex (3,5,9),true,(81749/200000)⟩⟩, .regular ⟨.polynomial 54,[11, 250, 248],⟨areaIndex (5,6,9),true,(342757/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[5],⟨areaIndex (0,2,5),true,(172931/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[247, 4, 299, 46, 297, 27, 262],⟨areaIndex (4,6,8),true,(118819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[246, 273, 46, 47, 31, 269, 254],⟨areaIndex (6,7,8),true,(55147/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,0,2, false⟩,[243, 28, 294, 301, 307, 18],⟨areaIndex (0,2,6),true,(12177/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 6,0,4, true⟩,[244, 29, 295, 302, 22, 299],⟨areaIndex (0,4,6),true,(100883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,0,5, true⟩,[245, 30, 296, 303, 11, 298],⟨areaIndex (0,5,6),true,(135427/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(135427/1000000)⟩, ⟨areaIndex (0,4,6),true,(100883/1000000)⟩, ⟨areaIndex (0,2,6),true,(12177/125000)⟩,
   ⟨areaIndex (6,7,8),true,(55147/500000)⟩, ⟨areaIndex (4,6,8),true,(118819/1000000)⟩, ⟨areaIndex (0,2,5),true,(172931/500000)⟩,
   ⟨areaIndex (5,6,9),true,(342757/1000000)⟩, ⟨areaIndex (3,5,9),true,(81749/200000)⟩, ⟨areaIndex (3,5,7),true,(67901/200000)⟩,
   ⟨areaIndex (2,3,6),true,(12949/40000)⟩, ⟨areaIndex (1,2,3),true,(13723/40000)⟩, ⟨areaIndex (0,4,5),true,(172931/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 6,1,2, false⟩,[246, 31, 297, 304, 315, 10, 292],⟨areaIndex (1,2,6),true,(61273/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,5,9, false⟩,[247, 32, 298, 305, 242, 8],⟨areaIndex (5,6,9),false,(623869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[243, 259, 35, 40, 315, 238],⟨areaIndex (1,5,7),false,(173407/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 6,3,4, false⟩,[243, 31, 300, 28, 27, 270, 269],⟨areaIndex (3,4,6),true,(119213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[242, 171, 68, 293, 291, 0, 33],⟨areaIndex (4,6,7),true,(133979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[242, 35, 291, 292, 294, 158, 13],⟨areaIndex (3,6,7),true,(59957/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[3, 24, 290, 292, 298, 64, 278],⟨areaIndex (2,6,9),true,(62191/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,6,9, true⟩,[176, 272, 44, 26, 0, 234, 5],⟨areaIndex (6,8,9),false,(271971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[170, 2, 282, 24, 40, 275, 12],⟨areaIndex (4,7,8),true,(141867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, false⟩,[242, 271, 46, 41, 259, 254],⟨areaIndex (0,5,8),false,(243851/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[242, 1, 283, 289, 179, 280, 32],⟨areaIndex (3,5,7),false,(127597/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[241, 265, 283, 284, 16, 34, 310],⟨areaIndex (0,5,7),true,(19289/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(19289/62500)⟩, ⟨areaIndex (3,5,7),false,(127597/200000)⟩, ⟨areaIndex (0,5,8),false,(243851/500000)⟩,
   ⟨areaIndex (4,7,8),true,(141867/1000000)⟩, ⟨areaIndex (6,8,9),false,(271971/500000)⟩, ⟨areaIndex (2,6,9),true,(62191/500000)⟩,
   ⟨areaIndex (3,6,7),true,(59957/500000)⟩, ⟨areaIndex (4,6,7),true,(133979/1000000)⟩, ⟨areaIndex (3,4,6),true,(119213/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(173407/250000)⟩, ⟨areaIndex (5,6,9),false,(623869/1000000)⟩, ⟨areaIndex (1,2,6),true,(61273/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 270, 26, 277, 294, 90],⟨areaIndex (2,5,8),true,(31973/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,2, false⟩,[240, 268, 180, 7, 323, 15, 34],⟨areaIndex (0,2,7),true,(196313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[241, 269, 181, 8, 40, 39, 309],⟨areaIndex (0,7,8),true,(4749/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,1,2, false⟩,[242, 270, 182, 9, 25, 14, 307],⟨areaIndex (1,2,7),true,(223/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(6,9,8), 7,0,9, false⟩,[8, 270, 271, 19, 313, 311],⟨areaIndex (0,7,9),true,(33639/250000)⟩⟩, .regular ⟨.polynomial 69,[329, 18, 304],⟨areaIndex (0,1,4),true,(286883/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[297, 291, 9],⟨areaIndex (2,4,8),true,(327867/1000000)⟩⟩, .regular ⟨.polynomial 59,[13, 186, 274],⟨areaIndex (3,6,9),true,(73863/200000)⟩⟩,
   .regular ⟨.polynomial 60,[282, 24, 280],⟨areaIndex (4,5,6),true,(304819/1000000)⟩⟩, .regular ⟨.polynomial 67,[16, 140, 276],⟨areaIndex (4,6,9),true,(368329/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[25, 277, 276],⟨areaIndex (6,8,9),true,(148147/500000)⟩⟩, .regular ⟨.polynomial 4,[338, 326, 36, 44, 275],⟨areaIndex (0,1,9),true,(121847/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(121847/1000000)⟩, ⟨areaIndex (6,8,9),true,(148147/500000)⟩, ⟨areaIndex (4,6,9),true,(368329/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(304819/1000000)⟩, ⟨areaIndex (3,6,9),true,(73863/200000)⟩, ⟨areaIndex (2,4,8),true,(327867/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(286883/1000000)⟩, ⟨areaIndex (0,7,9),true,(33639/250000)⟩, ⟨areaIndex (1,2,7),true,(223/1600)⟩,
   ⟨areaIndex (0,7,8),true,(4749/20000)⟩, ⟨areaIndex (0,2,7),true,(196313/1000000)⟩, ⟨areaIndex (2,5,8),true,(31973/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 8,[48, 319, 327, 326, 267],⟨areaIndex (0,3,8),true,(39877/200000)⟩⟩, .regular ⟨.polynomial 10,[329, 320, 0, 322, 271],⟨areaIndex (0,6,8),true,(105553/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[306, 299, 305, 13, 258],⟨areaIndex (2,5,7),true,(28213/200000)⟩⟩, .regular ⟨.polynomial 14,[2, 293, 330, 294, 255],⟨areaIndex (0,3,4),true,(159863/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[310, 286, 1, 293, 17],⟨areaIndex (2,5,8),true,(127893/1000000)⟩⟩, .regular ⟨.polynomial 18,[4, 285, 324, 294, 257],⟨areaIndex (0,5,8),true,(159863/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[20, 258, 5, 286, 325],⟨areaIndex (3,5,8),false,(21157/62500)⟩⟩, .regular ⟨.polynomial 19,[7, 302, 326, 323, 266],⟨areaIndex (0,2,9),true,(65271/500000)⟩⟩,
   .regular ⟨.polynomial 21,[335, 47, 327, 298, 275],⟨areaIndex (3,8,9),true,(223219/1000000)⟩⟩, .regular ⟨.polynomial 28,[316, 328, 300, 1, 14, 336, 276],⟨areaIndex (2,3,8),true,(365699/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[289, 324, 291, 51, 40, 323, 272],⟨areaIndex (5,6,7),true,(156811/1000000)⟩⟩, .regular ⟨.polynomial 63,[345, 322, 318, 347, 7, 34, 286],⟨areaIndex (1,3,6),true,(53963/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,6),true,(53963/500000)⟩, ⟨areaIndex (5,6,7),true,(156811/1000000)⟩, ⟨areaIndex (2,3,8),true,(365699/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(223219/1000000)⟩, ⟨areaIndex (0,2,9),true,(65271/500000)⟩, ⟨areaIndex (3,5,8),false,(21157/62500)⟩,
   ⟨areaIndex (0,5,8),true,(159863/1000000)⟩, ⟨areaIndex (2,5,8),true,(127893/1000000)⟩, ⟨areaIndex (0,3,4),true,(159863/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(28213/200000)⟩, ⟨areaIndex (0,6,8),true,(105553/1000000)⟩, ⟨areaIndex (0,3,8),true,(39877/200000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 32,[8, 308, 302, 22, 339, 315, 279],⟨areaIndex (2,3,7),true,(110967/1000000)⟩⟩, .regular ⟨.polynomial 68,[44, 18, 95, 304, 318, 299, 206],⟨areaIndex (4,8,9),true,(95413/500000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 292, 304, 23, 341, 29, 281],⟨areaIndex (3,7,8),true,(76923/500000)⟩⟩, .regular ⟨.polynomial 42,[351, 343, 3],⟨areaIndex (0,1,3),true,(146963/500000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 10, 305],⟨areaIndex (0,3,5),true,(56531/125000)⟩⟩, .regular ⟨.polynomial 45,[343, 11, 303],⟨areaIndex (0,4,5),true,(345863/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[26, 331, 5],⟨areaIndex (1,2,3),true,(171671/500000)⟩⟩, .regular ⟨.polynomial 47,[6, 317, 37],⟨areaIndex (2,3,6),true,(323881/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[17, 316, 301],⟨areaIndex (2,5,9),true,(65413/200000)⟩⟩, .regular ⟨.polynomial 50,[310, 6, 303],⟨areaIndex (3,5,7),true,(169923/500000)⟩⟩,
   .regular ⟨.polynomial 51,[311, 13, 302],⟨areaIndex (3,5,9),true,(409219/1000000)⟩⟩, .regular ⟨.polynomial 54,[12, 304, 302],⟨areaIndex (5,6,9),true,(342811/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(342811/1000000)⟩, ⟨areaIndex (3,5,9),true,(409219/1000000)⟩, ⟨areaIndex (3,5,7),true,(169923/500000)⟩,
   ⟨areaIndex (2,5,9),true,(65413/200000)⟩, ⟨areaIndex (2,3,6),true,(323881/1000000)⟩, ⟨areaIndex (1,2,3),true,(171671/500000)⟩,
   ⟨areaIndex (0,4,5),true,(345863/1000000)⟩, ⟨areaIndex (0,3,5),true,(56531/125000)⟩, ⟨areaIndex (0,1,3),true,(146963/500000)⟩,
   ⟨areaIndex (3,7,8),true,(76923/500000)⟩, ⟨areaIndex (4,8,9),true,(95413/500000)⟩, ⟨areaIndex (2,3,7),true,(110967/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 56,[6],⟨areaIndex (0,2,5),true,(345863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[301, 5, 353, 51, 351, 30, 316],⟨areaIndex (4,6,8),true,(7429/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[300, 327, 50, 52, 35, 323, 308],⟨areaIndex (6,7,8),true,(110313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,0,2, false⟩,[297, 31, 348, 355, 361, 19],⟨areaIndex (0,2,6),true,(97419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 6,0,5, true⟩,[298, 32, 349, 356, 11, 351],⟨areaIndex (0,5,6),true,(33857/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,1,2, false⟩,[299, 33, 350, 357, 368, 10, 345],⟨areaIndex (1,2,6),true,(122577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 6,5,9, false⟩,[300, 34, 351, 358, 295, 7],⟨areaIndex (5,6,9),false,(623813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[296, 312, 38, 43, 368, 291],⟨areaIndex (1,5,7),false,(86699/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 6,3,4, false⟩,[296, 33, 353, 30, 28, 323, 322],⟨areaIndex (3,4,6),true,(119221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[295, 224, 121, 346, 344, 0, 35],⟨areaIndex (4,6,7),true,(66999/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[295, 37, 344, 345, 347, 211, 12],⟨areaIndex (3,6,7),true,(2399/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[3, 24, 343, 345, 351, 14, 331],⟨areaIndex (2,6,9),true,(3887/31250)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(3887/31250)⟩, ⟨areaIndex (3,6,7),true,(2399/20000)⟩, ⟨areaIndex (4,6,7),true,(66999/500000)⟩,
   ⟨areaIndex (3,4,6),true,(119221/1000000)⟩, ⟨areaIndex (1,5,7),false,(86699/125000)⟩, ⟨areaIndex (5,6,9),false,(623813/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(122577/1000000)⟩, ⟨areaIndex (0,5,6),true,(33857/250000)⟩, ⟨areaIndex (0,2,6),true,(97419/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(110313/1000000)⟩, ⟨areaIndex (4,6,8),true,(7429/62500)⟩, ⟨areaIndex (0,2,5),true,(345863/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,6,9, true⟩,[229, 325, 31, 26, 0, 287, 5],⟨areaIndex (6,8,9),false,(543899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[223, 2, 335, 24, 42, 328, 11],⟨areaIndex (4,7,8),true,(70983/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, false⟩,[295, 324, 33, 43, 312, 307],⟨areaIndex (0,5,8),false,(487341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[295, 1, 336, 342, 232, 333, 32],⟨areaIndex (3,5,7),false,(637793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[294, 318, 336, 337, 15, 34, 363],⟨areaIndex (0,5,7),true,(2469/8000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 323, 26, 330, 347, 38],⟨areaIndex (2,5,8),true,(127931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,2, false⟩,[293, 321, 233, 7, 376, 14, 34],⟨areaIndex (0,2,7),true,(196323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[294, 322, 234, 8, 42, 41, 362],⟨areaIndex (0,7,8),true,(237487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,1,2, false⟩,[295, 323, 235, 9, 25, 14, 360],⟨areaIndex (1,2,7),true,(4357/31250)⟩⟩, .regular ⟨.barycentric ⟨(6,9,8), 7,0,9, false⟩,[8, 323, 324, 18, 366, 364],⟨areaIndex (0,7,9),true,(134567/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[349, 343, 8],⟨areaIndex (2,4,8),true,(163983/500000)⟩⟩, .regular ⟨.polynomial 59,[12, 238, 326],⟨areaIndex (3,6,9),true,(369351/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(369351/1000000)⟩, ⟨areaIndex (2,4,8),true,(163983/500000)⟩, ⟨areaIndex (0,7,9),true,(134567/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(4357/31250)⟩, ⟨areaIndex (0,7,8),true,(237487/1000000)⟩, ⟨areaIndex (0,2,7),true,(196323/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(127931/1000000)⟩, ⟨areaIndex (0,5,7),true,(2469/8000)⟩, ⟨areaIndex (3,5,7),false,(637793/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(487341/1000000)⟩, ⟨areaIndex (4,7,8),true,(70983/500000)⟩, ⟨areaIndex (6,8,9),false,(543899/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 60,[334, 22, 332],⟨areaIndex (4,5,6),true,(9527/31250)⟩⟩, .regular ⟨.polynomial 67,[15, 192, 328],⟨areaIndex (4,6,9),true,(92087/250000)⟩⟩,
   .regular ⟨.polynomial 61,[23, 329, 328],⟨areaIndex (6,8,9),true,(296313/1000000)⟩⟩, .regular ⟨.polynomial 4,[390, 378, 35, 43, 327],⟨areaIndex (0,1,9),true,(60931/500000)⟩⟩,
   .regular ⟨.polynomial 12,[356, 349, 355, 10, 308],⟨areaIndex (2,5,7),true,(8817/62500)⟩⟩, .regular ⟨.polynomial 62,[359, 335, 0, 342, 13],⟨areaIndex (2,5,8),true,(31983/250000)⟩⟩,
   .regular ⟨.polynomial 18,[15, 306, 53, 334, 373],⟨areaIndex (3,5,8),false,(169121/500000)⟩⟩, .regular ⟨.polynomial 19,[3, 350, 374, 371, 314],⟨areaIndex (0,2,9),true,(32637/250000)⟩⟩,
   .regular ⟨.polynomial 21,[383, 42, 375, 346, 323],⟨areaIndex (3,8,9),true,(1119/5000)⟩⟩, .regular ⟨.polynomial 28,[364, 376, 348, 1, 10, 384, 324],⟨areaIndex (2,3,8),true,(182889/500000)⟩⟩,
   .regular ⟨.polynomial 30,[337, 372, 339, 46, 34, 371, 320],⟨areaIndex (5,6,7),true,(78411/500000)⟩⟩, .regular ⟨.polynomial 63,[393, 370, 366, 395, 55, 29, 334],⟨areaIndex (1,3,6),true,(26983/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,6),true,(26983/250000)⟩, ⟨areaIndex (5,6,7),true,(78411/500000)⟩, ⟨areaIndex (2,3,8),true,(182889/500000)⟩,
   ⟨areaIndex (3,8,9),true,(1119/5000)⟩, ⟨areaIndex (0,2,9),true,(32637/250000)⟩, ⟨areaIndex (3,5,8),false,(169121/500000)⟩,
   ⟨areaIndex (2,5,8),true,(31983/250000)⟩, ⟨areaIndex (2,5,7),true,(8817/62500)⟩, ⟨areaIndex (0,1,9),true,(60931/500000)⟩,
   ⟨areaIndex (6,8,9),true,(296313/1000000)⟩, ⟨areaIndex (4,6,9),true,(92087/250000)⟩, ⟨areaIndex (4,5,6),true,(9527/31250)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 32,[56, 356, 350, 17, 387, 363, 327],⟨areaIndex (2,3,7),true,(13871/125000)⟩⟩, .regular ⟨.polynomial 68,[38, 14, 40, 352, 366, 347, 254],⟨areaIndex (4,8,9),true,(95521/500000)⟩⟩,
   .regular ⟨.polynomial 38,[58, 340, 352, 18, 389, 24, 329],⟨areaIndex (3,7,8),true,(19241/125000)⟩⟩, .regular ⟨.polynomial 42,[399, 391, 3],⟨areaIndex (0,1,3),true,(73483/250000)⟩⟩,
   .regular ⟨.polynomial 46,[19, 377, 3],⟨areaIndex (1,2,3),true,(10731/31250)⟩⟩, .regular ⟨.polynomial 47,[4, 363, 30],⟨areaIndex (2,3,6),true,(161959/500000)⟩⟩,
   .regular ⟨.polynomial 49,[13, 362, 347],⟨areaIndex (2,5,9),true,(10221/31250)⟩⟩, .regular ⟨.polynomial 50,[356, 4, 349],⟨areaIndex (3,5,7),true,(42491/125000)⟩⟩,
   .regular ⟨.polynomial 51,[357, 11, 348],⟨areaIndex (3,5,9),true,(2049/5000)⟩⟩, .regular ⟨.polynomial 54,[10, 350, 348],⟨areaIndex (5,6,9),true,(171411/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[346, 4, 398, 42, 396, 23, 361],⟨areaIndex (4,6,8),true,(951/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[345, 372, 42, 43, 27, 368, 353],⟨areaIndex (6,7,8),true,(55159/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(55159/500000)⟩, ⟨areaIndex (4,6,8),true,(951/8000)⟩, ⟨areaIndex (5,6,9),true,(171411/500000)⟩,
   ⟨areaIndex (3,5,9),true,(2049/5000)⟩, ⟨areaIndex (3,5,7),true,(42491/125000)⟩, ⟨areaIndex (2,5,9),true,(10221/31250)⟩,
   ⟨areaIndex (2,3,6),true,(161959/500000)⟩, ⟨areaIndex (1,2,3),true,(10731/31250)⟩, ⟨areaIndex (0,1,3),true,(73483/250000)⟩,
   ⟨areaIndex (3,7,8),true,(19241/125000)⟩, ⟨areaIndex (4,8,9),true,(95521/500000)⟩, ⟨areaIndex (2,3,7),true,(13871/125000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 6,0,2, false⟩,[342, 24, 393, 400, 406, 16],⟨areaIndex (0,2,6),true,(4871/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,1,2, false⟩,[343, 25, 394, 401, 412, 8, 389],⟨areaIndex (1,2,6),true,(122583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 6,5,9, false⟩,[344, 26, 395, 402, 339, 5],⟨areaIndex (5,6,9),false,(9746/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[340, 356, 29, 34, 412, 335],⟨areaIndex (1,5,7),false,(34679/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 6,3,4, false⟩,[340, 25, 397, 74, 72, 367, 366],⟨areaIndex (3,4,6),true,(59611/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[339, 268, 165, 390, 388, 0, 27],⟨areaIndex (4,6,7),true,(67/500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[339, 29, 388, 389, 391, 255, 10],⟨areaIndex (3,6,7),true,(59979/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[3, 20, 387, 389, 395, 12, 375],⟨areaIndex (2,6,9),true,(24877/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,6,9, true⟩,[273, 369, 26, 22, 0, 331, 5],⟨areaIndex (6,8,9),false,(271923/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[267, 2, 379, 20, 34, 372, 10],⟨areaIndex (4,7,8),true,(14199/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[338, 0, 379, 385, 275, 376, 27],⟨areaIndex (3,5,7),false,(318873/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[0, 365, 20, 372, 389, 30],⟨areaIndex (2,5,8),true,(63971/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(63971/500000)⟩, ⟨areaIndex (3,5,7),false,(318873/500000)⟩, ⟨areaIndex (4,7,8),true,(14199/100000)⟩,
   ⟨areaIndex (6,8,9),false,(271923/500000)⟩, ⟨areaIndex (2,6,9),true,(24877/200000)⟩, ⟨areaIndex (3,6,7),true,(59979/500000)⟩,
   ⟨areaIndex (4,6,7),true,(67/500)⟩, ⟨areaIndex (3,4,6),true,(59611/500000)⟩, ⟨areaIndex (1,5,7),false,(34679/50000)⟩,
   ⟨areaIndex (5,6,9),false,(9746/15625)⟩, ⟨areaIndex (1,2,6),true,(122583/1000000)⟩, ⟨areaIndex (0,2,6),true,(4871/50000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[335, 363, 275, 5, 83, 82, 403],⟨areaIndex (0,7,8),true,(47499/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,1,2, false⟩,[336, 364, 276, 6, 20, 11, 401],⟨areaIndex (1,2,7),true,(69717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(6,9,8), 7,0,9, false⟩,[5, 364, 365, 14, 407, 405],⟨areaIndex (0,7,9),true,(6729/50000)⟩⟩, .regular ⟨.polynomial 70,[1, 400, 26],⟨areaIndex (1,2,3),true,(171701/500000)⟩⟩,
   .regular ⟨.polynomial 71,[27, 386, 9],⟨areaIndex (2,3,6),true,(161963/500000)⟩⟩, .regular ⟨.polynomial 58,[392, 386, 7],⟨areaIndex (2,4,8),true,(32799/100000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 281, 369],⟨areaIndex (3,6,9),true,(369359/1000000)⟩⟩, .regular ⟨.polynomial 60,[377, 20, 375],⟨areaIndex (4,5,6),true,(2439/8000)⟩⟩,
   .regular ⟨.polynomial 67,[14, 235, 371],⟨areaIndex (4,6,9),true,(7367/20000)⟩⟩, .regular ⟨.polynomial 61,[21, 372, 371],⟨areaIndex (6,8,9),true,(148159/500000)⟩⟩,
   .regular ⟨.polynomial 4,[433, 421, 30, 38, 370],⟨areaIndex (0,1,9),true,(24373/200000)⟩⟩, .regular ⟨.polynomial 12,[399, 392, 398, 11, 351],⟨areaIndex (2,5,7),true,(70537/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(70537/500000)⟩, ⟨areaIndex (0,1,9),true,(24373/200000)⟩, ⟨areaIndex (6,8,9),true,(148159/500000)⟩,
   ⟨areaIndex (4,6,9),true,(7367/20000)⟩, ⟨areaIndex (4,5,6),true,(2439/8000)⟩, ⟨areaIndex (3,6,9),true,(369359/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(32799/100000)⟩, ⟨areaIndex (2,3,6),true,(161963/500000)⟩, ⟨areaIndex (1,2,3),true,(171701/500000)⟩,
   ⟨areaIndex (0,7,9),true,(6729/50000)⟩, ⟨areaIndex (1,2,7),true,(69717/500000)⟩, ⟨areaIndex (0,7,8),true,(47499/200000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 19,[1, 391, 415, 412, 355],⟨areaIndex (0,2,9),true,(130549/1000000)⟩⟩, .regular ⟨.polynomial 21,[424, 35, 416, 387, 364],⟨areaIndex (3,8,9),true,(22397/100000)⟩⟩,
   .regular ⟨.polynomial 28,[405, 417, 389, 1, 8, 425, 365],⟨areaIndex (2,3,8),true,(365797/1000000)⟩⟩, .regular ⟨.polynomial 30,[378, 413, 380, 39, 29, 412, 361],⟨areaIndex (5,6,7),true,(19603/125000)⟩⟩,
   .regular ⟨.polynomial 68,[31, 10, 33, 391, 405, 386, 293],⟨areaIndex (4,8,9),true,(5977/31250)⟩⟩, .regular ⟨.polynomial 38,[97, 379, 391, 16, 428, 19, 368],⟨areaIndex (3,7,8),true,(38487/250000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 398, 383],⟨areaIndex (2,5,9),true,(163537/500000)⟩⟩, .regular ⟨.polynomial 50,[392, 1, 385],⟨areaIndex (3,5,7),true,(84987/250000)⟩⟩,
   .regular ⟨.polynomial 51,[393, 6, 384],⟨areaIndex (3,5,9),true,(40997/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[381, 16, 433, 32, 431, 15, 396],⟨areaIndex (4,6,8),true,(59439/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[380, 407, 77, 33, 21, 403, 388],⟨areaIndex (6,7,8),true,(110319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,1,2, false⟩,[377, 16, 428, 435, 446, 19, 423],⟨areaIndex (1,2,6),true,(15323/125000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(15323/125000)⟩, ⟨areaIndex (6,7,8),true,(110319/1000000)⟩, ⟨areaIndex (4,6,8),true,(59439/500000)⟩,
   ⟨areaIndex (3,5,9),true,(40997/100000)⟩, ⟨areaIndex (3,5,7),true,(84987/250000)⟩, ⟨areaIndex (2,5,9),true,(163537/500000)⟩,
   ⟨areaIndex (3,7,8),true,(38487/250000)⟩, ⟨areaIndex (4,8,9),true,(5977/31250)⟩, ⟨areaIndex (5,6,7),true,(19603/125000)⟩,
   ⟨areaIndex (2,3,8),true,(365797/1000000)⟩, ⟨areaIndex (3,8,9),true,(22397/100000)⟩, ⟨areaIndex (0,2,9),true,(130549/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 6,5,9, false⟩,[378, 17, 429, 436, 373, 3],⟨areaIndex (5,6,9),false,(155931/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[374, 390, 22, 68, 446, 369],⟨areaIndex (1,5,7),false,(346783/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 6,3,4, false⟩,[374, 16, 431, 108, 106, 401, 400],⟨areaIndex (3,4,6),true,(119223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[373, 302, 199, 424, 422, 0, 18],⟨areaIndex (4,6,7),true,(134001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[373, 20, 422, 423, 425, 289, 8],⟨areaIndex (3,6,7),true,(2999/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[3, 13, 421, 423, 429, 10, 409],⟨areaIndex (2,6,9),true,(62193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,6,9, true⟩,[307, 403, 30, 15, 0, 365, 5],⟨areaIndex (6,8,9),false,(54383/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[301, 2, 413, 54, 25, 406, 9],⟨areaIndex (4,7,8),true,(28399/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, false⟩,[373, 402, 32, 26, 390, 385],⟨areaIndex (0,5,8),false,(487233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,2, false⟩,[368, 396, 308, 4, 451, 44, 20],⟨areaIndex (0,2,7),true,(98163/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[369, 397, 309, 5, 117, 116, 437],⟨areaIndex (0,7,8),true,(237497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,1,2, false⟩,[370, 398, 310, 6, 31, 11, 435],⟨areaIndex (1,2,7),true,(27887/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(27887/200000)⟩, ⟨areaIndex (0,7,8),true,(237497/1000000)⟩, ⟨areaIndex (0,2,7),true,(98163/500000)⟩,
   ⟨areaIndex (0,5,8),false,(487233/1000000)⟩, ⟨areaIndex (4,7,8),true,(28399/200000)⟩, ⟨areaIndex (6,8,9),false,(54383/100000)⟩,
   ⟨areaIndex (2,6,9),true,(62193/500000)⟩, ⟨areaIndex (3,6,7),true,(2999/25000)⟩, ⟨areaIndex (4,6,7),true,(134001/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(119223/1000000)⟩, ⟨areaIndex (1,5,7),false,(346783/500000)⟩, ⟨areaIndex (5,6,9),false,(155931/250000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(6,9,8), 7,0,9, false⟩,[5, 398, 399, 13, 441, 439],⟨areaIndex (0,7,9),true,(16823/125000)⟩⟩, .regular ⟨.polynomial 70,[1, 434, 60],⟨areaIndex (1,2,3),true,(343403/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[425, 420, 10],⟨areaIndex (2,4,6),true,(320001/1000000)⟩⟩, .regular ⟨.polynomial 58,[426, 420, 7],⟨areaIndex (2,4,8),true,(65599/200000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 315, 403],⟨areaIndex (3,6,9),true,(369361/1000000)⟩⟩, .regular ⟨.polynomial 60,[411, 19, 409],⟨areaIndex (4,5,6),true,(152439/500000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 378, 125, 406, 445],⟨areaIndex (3,5,8),false,(338161/1000000)⟩⟩, .regular ⟨.polynomial 21,[454, 26, 446, 417, 394],⟨areaIndex (3,8,9),true,(112073/500000)⟩⟩,
   .regular ⟨.polynomial 38,[124, 406, 418, 9, 455, 12, 395],⟨areaIndex (3,7,8),true,(4811/31250)⟩⟩, .regular ⟨.polynomial 50,[418, 0, 411],⟨areaIndex (3,5,7),true,(21247/62500)⟩⟩,
   .regular ⟨.polynomial 51,[419, 2, 410],⟨areaIndex (3,5,9),true,(205073/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,1,2, false⟩,[401, 6, 452, 459, 470, 9, 447],⟨areaIndex (1,2,6),true,(24517/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(24517/200000)⟩, ⟨areaIndex (3,5,9),true,(205073/500000)⟩, ⟨areaIndex (3,5,7),true,(21247/62500)⟩,
   ⟨areaIndex (3,7,8),true,(4811/31250)⟩, ⟨areaIndex (3,8,9),true,(112073/500000)⟩, ⟨areaIndex (3,5,8),false,(338161/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(152439/500000)⟩, ⟨areaIndex (3,6,9),true,(369361/1000000)⟩, ⟨areaIndex (2,4,8),true,(65599/200000)⟩,
   ⟨areaIndex (2,4,6),true,(320001/1000000)⟩, ⟨areaIndex (1,2,3),true,(343403/1000000)⟩, ⟨areaIndex (0,7,9),true,(16823/125000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[397, 413, 11, 91, 469, 392],⟨areaIndex (1,5,7),false,(693561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[394, 7, 443, 444, 446, 310, 3],⟨areaIndex (3,6,7),true,(119961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[1, 34, 442, 444, 450, 31, 430],⟨areaIndex (2,6,9),true,(124387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[321, 1, 433, 74, 11, 426, 29],⟨areaIndex (4,7,8),true,(141997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[392, 0, 433, 439, 329, 430, 9],⟨areaIndex (3,5,7),false,(159433/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[0, 419, 8, 426, 443, 41],⟨areaIndex (2,5,8),true,(25589/200000)⟩⟩,
   .regular ⟨.polynomial 58,[441, 435, 2],⟨areaIndex (2,4,8),true,(327997/1000000)⟩⟩, .regular ⟨.polynomial 59,[5, 330, 418],⟨areaIndex (3,6,9),true,(184681/500000)⟩⟩,
   .regular ⟨.polynomial 28,[447, 459, 431, 43, 1, 467, 407],⟨areaIndex (2,3,8),true,(182901/500000)⟩⟩, .regular ⟨.polynomial 68,[10, 2, 38, 432, 446, 427, 334],⟨areaIndex (4,8,9),true,(191393/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[469, 0, 461, 432, 409],⟨areaIndex (3,8,9),true,(224247/1000000)⟩⟩, .regular ⟨.polynomial 51,[432, 0, 423],⟨areaIndex (3,5,9),true,(410247/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(410247/1000000)⟩, ⟨areaIndex (3,8,9),true,(224247/1000000)⟩, ⟨areaIndex (4,8,9),true,(191393/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(182901/500000)⟩, ⟨areaIndex (3,6,9),true,(184681/500000)⟩, ⟨areaIndex (2,4,8),true,(327997/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(25589/200000)⟩, ⟨areaIndex (3,5,7),false,(159433/250000)⟩, ⟨areaIndex (4,7,8),true,(141997/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(124387/1000000)⟩, ⟨areaIndex (3,6,7),true,(119961/1000000)⟩, ⟨areaIndex (1,5,7),false,(693561/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 6,5,9, false⟩,[414, 4, 465, 472, 409, 0],⟨areaIndex (5,6,9),false,(623691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,6,9, true⟩,[338, 434, 7, 4, 10, 396, 0],⟨areaIndex (6,8,9),false,(108761/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(6,9,8), 7,0,9, false⟩,[0, 424, 425, 39, 467, 465],⟨areaIndex (0,7,9),true,(13459/100000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(13459/100000)⟩, ⟨areaIndex (6,8,9),false,(108761/200000)⟩, ⟨areaIndex (5,6,9),false,(623691/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(286883/1000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,2,7),true,(98163/500000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,6),true,(33857/250000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,6,8),true,(105553/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(13459/100000)⟩, ⟨areaIndex (0,8,9),true,(347/500)⟩,
   ⟨areaIndex (1,2,6),true,(24517/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (2,4,6),true,(320001/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(327997/1000000)⟩, ⟨areaIndex (2,5,9),true,(163537/500000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(184681/500000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (6,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state33.contains) = true := by decide +kernel
  intro e he
  exact hb34 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmpmmpmmStage0
