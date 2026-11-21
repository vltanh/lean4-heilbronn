module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLHmpmmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmpmmpmpStage0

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
   Bracket.fact (0,6,9) true, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (2,4,6) true, Bracket.fact (3,5,6) true, Bracket.fact (4,6,9) true,
   Bracket.fact (5,6,8) true, Bracket.fact (1,7,9) false, Bracket.fact (5,6,9) true,
   Bracket.fact (2,6,8) false, Bracket.fact (6,8,9) false, Bracket.fact (2,6,7) false,
   Bracket.fact (0,6,7) true, Bracket.fact (0,6,8) true, Bracket.fact (5,6,7) true,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (3,6,8) false,
   Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(401149209/500000000)⟩, ⟨areaIndex (2,8,9),false,(18007961367/40000000000)⟩, ⟨areaIndex (2,5,9),false,(6631671/10000000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,4,8),false,(1083693/2000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,9),false,(120431961/500000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (1,8,9),false,(1509655531387/2000000000000)⟩,
   ⟨areaIndex (1,5,7),false,(29803699663/40000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,8,9),false,(755543/1000000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(498605696691/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(844492432641/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(216844169913/500000000000)⟩, ⟨areaIndex (0,1,8),false,(410906022369/1000000000000)⟩,
   ⟨areaIndex (0,1,7),false,(76655357151/200000000000)⟩, ⟨areaIndex (0,1,4),false,(116820352777/200000000000)⟩, ⟨areaIndex (0,1,3),false,(295789305763/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(3368329/10000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,6,9),true,(279/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(292699165397/1000000000000)⟩,
   ⟨areaIndex (2,3,5),true,(736291/1000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(47403352913/250000000000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(736291/1000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(145789/500000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(60662957541/500000000000)⟩, ⟨areaIndex (0,5,7),true,(22755316313/125000000000)⟩, ⟨areaIndex (0,4,9),true,(388616646339/1000000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(89281/250000)⟩, ⟨areaIndex (0,3,4),true,(155507567359/1000000000000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(279/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (153/500) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (153/500) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (498605696691/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (216844169913/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (410906022369/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (3368329/10000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (292699165397/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (47403352913/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (60662957541/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (22755316313/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (388616646339/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,4) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,1,9) 6

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,9) 6

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (0,5,9) 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (1,4,5) 6

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,2,4,6,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨1,0,3,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨1,3,4,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨1,4,5,6,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,2,3,4,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 2 1 3 4 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 6 1 2 4 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 4 0 2 6 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 4 0 2 6 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 6 0 5 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 4 0 1 3 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 5 0 3 4 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 8 0 2 3 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 5 9 2 3 7 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 5 9 2 4 7 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 6 7 0 1 3 5

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 6 7 0 2 3 4

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 7 8 0 2 4 5

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 7 9 1 4 5 6

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,1,4,6)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,2,6,7)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,2,6,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,3,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,5,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,7,8,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (1,2,3,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,2,4,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,5,6,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,3,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (2,4,6,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,4,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (3,5,7,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (3,5,8,9)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (5,6,7,9)

def clause43 : Clause := [(relation43.index facts false).getD []]

def terms44 : SignedPoly := [((1),[(0,1,4),(0,1,7)]), ((-1023/1000),[(0,1,4)]), ((-1023/1000),[(0,4,7)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 4) (c := 3) (d := 7) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms45 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms46 : SignedPoly := [((-1),[(2,4,8),(2,8,9)]), ((-1023/1000),[(2,4,8)]), ((1023/1000),[(4,8,9)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms47 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,6,7)]), ((-1),[(3,6,7)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 0 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,6,7)]), ((-1),[(4,6,7)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 0 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation51 : Relation := .fan (0,3,9) 7

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .fan (0,8,9) 7

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (1,2,4) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (1,3,9) 7

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (2,4,8) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (3,5,7) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (3,5,9) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (3,6,9) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (4,5,7) 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨0,2,3,6,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨0,2,6,8,9⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨6,0,2,5,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨7,0,1,2,3⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 0 2 1 3 4 6

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 0 2 1 3 4 9

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 2 4 0 3 6 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 4 7 0 2 3 9

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 7 9 2 3 4 5

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (0,2,3,9)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (0,2,5,6)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (0,4,7,9)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (1,4,7,9)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .fan (0,1,3) 6

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨0,2,5,6,9⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 5 8 0 1 3 7

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (0,3,5,8)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .fan (0,2,5) 6

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .plucker ⟨2,0,3,5,9⟩

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .six 4 8 2 3 5 9

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨7,0,1,2,4⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨7,0,1,3,9⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .fan (0,4,9) 7

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 0 2 1 3 6 9

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .affine (0,1,6,9)

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .affine (1,3,7,9)

def clause89 : Clause := [(relation89.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[25, 85, 60],⟨areaIndex (0,4,6),false,(199051/500000)⟩⟩, .regular ⟨.polynomial 1,[23, 86, 71],⟨areaIndex (1,6,9),false,(247689/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[21, 82, 72],⟨areaIndex (2,6,9),false,(156303/500000)⟩⟩, .regular ⟨.polynomial 3,[78, 75, 37],⟨areaIndex (0,4,5),true,(12293/40000)⟩⟩,
   .regular ⟨.polynomial 4,[77, 73, 34],⟨areaIndex (0,5,9),true,(184021/500000)⟩⟩, .regular ⟨.polynomial 5,[15, 65, 64],⟨areaIndex (4,5,6),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[88, 76, 86, 80, 25],⟨areaIndex (0,4,6),true,(201929/1000000)⟩⟩, .regular ⟨.polynomial 7,[93, 70, 91, 71, 16],⟨areaIndex (0,1,3),true,(17957/62500)⟩⟩,
   .regular ⟨.polynomial 8,[73, 65, 70, 69, 19],⟨areaIndex (1,4,9),true,(154891/500000)⟩⟩, .regular ⟨.polynomial 9,[69, 66, 0, 68, 19],⟨areaIndex (1,6,9),true,(105891/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[93, 60, 89, 65, 30],⟨areaIndex (2,3,7),true,(11069/100000)⟩⟩, .regular ⟨.polynomial 11,[93, 63, 89, 66, 32],⟨areaIndex (2,4,9),true,(115551/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(115551/1000000)⟩, ⟨areaIndex (2,3,7),true,(11069/100000)⟩, ⟨areaIndex (1,6,9),true,(105891/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(154891/500000)⟩, ⟨areaIndex (0,1,3),true,(17957/62500)⟩, ⟨areaIndex (0,4,6),true,(201929/1000000)⟩,
   ⟨areaIndex (4,5,6),false,(695577/1000000)⟩, ⟨areaIndex (0,5,9),true,(184021/500000)⟩, ⟨areaIndex (0,4,5),true,(12293/40000)⟩,
   ⟨areaIndex (2,6,9),false,(156303/500000)⟩, ⟨areaIndex (1,6,9),false,(247689/1000000)⟩, ⟨areaIndex (0,4,6),false,(199051/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[61, 52, 0, 53, 19],⟨areaIndex (4,8,9),true,(14989/125000)⟩⟩, .regular ⟨.polynomial 13,[67, 42, 60, 52, 13],⟨areaIndex (2,5,8),true,(117689/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[66, 1, 58, 54, 17],⟨areaIndex (3,8,9),true,(121237/1000000)⟩⟩, .regular ⟨.polynomial 15,[80, 94, 57, 102, 78, 97, 36],⟨areaIndex (1,4,7),true,(70257/500000)⟩⟩,
   .regular ⟨.polynomial 16,[84, 87, 66, 101, 0, 96, 15],⟨areaIndex (1,2,7),true,(24533/200000)⟩⟩, .regular ⟨.polynomial 17,[97, 1, 88, 85, 96, 77, 42],⟨areaIndex (2,6,7),true,(113219/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[98, 9, 88, 86, 96, 78, 43],⟨areaIndex (2,6,9),true,(140169/1000000)⟩⟩, .regular ⟨.polynomial 19,[49, 104, 88, 78, 14, 75, 17],⟨areaIndex (0,5,7),true,(104013/500000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 70, 83, 102, 104, 75, 32],⟨areaIndex (0,3,7),true,(160207/1000000)⟩⟩, .regular ⟨.polynomial 21,[98, 7, 62, 102, 96, 75, 26],⟨areaIndex (0,3,8),true,(25573/200000)⟩⟩,
   .regular ⟨.polynomial 22,[105, 51, 74, 94, 100, 61, 39],⟨areaIndex (2,5,8),true,(64647/500000)⟩⟩, .regular ⟨.polynomial 23,[12, 52, 69, 61, 76, 53, 25],⟨areaIndex (3,7,8),true,(19139/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(19139/200000)⟩, ⟨areaIndex (2,5,8),true,(64647/500000)⟩, ⟨areaIndex (0,3,8),true,(25573/200000)⟩,
   ⟨areaIndex (0,3,7),true,(160207/1000000)⟩, ⟨areaIndex (0,5,7),true,(104013/500000)⟩, ⟨areaIndex (2,6,9),true,(140169/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(113219/1000000)⟩, ⟨areaIndex (1,2,7),true,(24533/200000)⟩, ⟨areaIndex (1,4,7),true,(70257/500000)⟩,
   ⟨areaIndex (3,8,9),true,(121237/1000000)⟩, ⟨areaIndex (2,5,8),true,(117689/1000000)⟩, ⟨areaIndex (4,8,9),true,(14989/125000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[74, 53, 70, 57, 73, 54, 26],⟨areaIndex (4,7,8),true,(99403/1000000)⟩⟩, .regular ⟨.polynomial 25,[89, 96, 101, 81, 111, 62, 51],⟨areaIndex (5,6,7),true,(11657/62500)⟩⟩,
   .regular ⟨.polynomial 26,[81, 97, 103, 8, 108, 63, 47],⟨areaIndex (4,6,7),true,(27579/250000)⟩⟩, .regular ⟨.polynomial 27,[109, 58, 23, 73, 108, 2, 32],⟨areaIndex (0,7,8),true,(137091/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[89, 56, 87, 60, 88, 58, 22],⟨areaIndex (1,7,9),true,(117657/1000000)⟩⟩, .regular ⟨.polynomial 29,[114, 22, 89],⟨areaIndex (0,1,4),true,(387929/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[110, 101, 12],⟨areaIndex (0,2,7),true,(299219/1000000)⟩⟩, .regular ⟨.polynomial 31,[111, 101, 12],⟨areaIndex (0,2,9),true,(326169/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 101, 67],⟨areaIndex (0,3,9),true,(346207/1000000)⟩⟩, .regular ⟨.polynomial 33,[13, 102, 63],⟨areaIndex (0,5,9),true,(197013/500000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 103, 61],⟨areaIndex (0,8,9),true,(323091/1000000)⟩⟩, .regular ⟨.polynomial 35,[18, 98, 24],⟨areaIndex (1,2,3),true,(65271/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(65271/200000)⟩, ⟨areaIndex (0,8,9),true,(323091/1000000)⟩, ⟨areaIndex (0,5,9),true,(197013/500000)⟩,
   ⟨areaIndex (0,3,9),true,(346207/1000000)⟩, ⟨areaIndex (0,2,9),true,(326169/1000000)⟩, ⟨areaIndex (0,2,7),true,(299219/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(387929/1000000)⟩, ⟨areaIndex (1,7,9),true,(117657/1000000)⟩, ⟨areaIndex (0,7,8),true,(137091/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(27579/250000)⟩, ⟨areaIndex (5,6,7),true,(11657/62500)⟩, ⟨areaIndex (4,7,8),true,(99403/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[19, 20, 86],⟨areaIndex (1,2,4),true,(356179/1000000)⟩⟩, .regular ⟨.polynomial 37,[96, 93, 11],⟨areaIndex (1,5,7),true,(11641/31250)⟩⟩,
   .regular ⟨.polynomial 38,[27, 84, 14],⟨areaIndex (2,3,8),true,(59877/200000)⟩⟩, .regular ⟨.polynomial 39,[89, 21, 12],⟨areaIndex (2,4,6),true,(63307/200000)⟩⟩,
   .regular ⟨.polynomial 40,[90, 86, 15],⟨areaIndex (2,4,8),true,(285403/1000000)⟩⟩, .regular ⟨.polynomial 41,[80, 17, 72],⟨areaIndex (3,5,7),true,(56339/200000)⟩⟩,
   .regular ⟨.polynomial 42,[81, 27, 71],⟨areaIndex (3,5,9),true,(307237/1000000)⟩⟩, .regular ⟨.polynomial 43,[17, 73, 71],⟨areaIndex (5,6,9),true,(11641/31250)⟩⟩,
   .support 44 ⟨areaIndex (0,1,4), areaIndex (0,1,7), areaIndex (0,4,7), (1023/1000)⟩ [14, 68] ⟨areaIndex (0,4,7),true,(242587/1000000)⟩, .support 45 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [89, 49] ⟨areaIndex (2,4,9),true,(131223/1000000)⟩,
   .support 46 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [5, 47] ⟨areaIndex (4,8,9),true,(159803/1000000)⟩, .regular ⟨.polynomial 47,[43],⟨areaIndex (0,2,5),true,(12293/40000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(12293/40000)⟩, ⟨areaIndex (4,8,9),true,(159803/1000000)⟩, ⟨areaIndex (2,4,9),true,(131223/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(242587/1000000)⟩, ⟨areaIndex (5,6,9),true,(11641/31250)⟩, ⟨areaIndex (3,5,9),true,(307237/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(56339/200000)⟩, ⟨areaIndex (2,4,8),true,(285403/1000000)⟩, ⟨areaIndex (2,4,6),true,(63307/200000)⟩,
   ⟨areaIndex (2,3,8),true,(59877/200000)⟩, ⟨areaIndex (1,5,7),true,(11641/31250)⟩, ⟨areaIndex (1,2,4),true,(356179/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 48,[91],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[73, 105, 120, 134, 17, 115, 94],⟨areaIndex (2,6,9),true,(149577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,3,4, false⟩,[74, 106, 121, 135, 127, 115, 92],⟨areaIndex (3,4,6),true,(31287/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,5,8, true⟩,[75, 107, 122, 136, 123, 109, 82],⟨areaIndex (5,6,8),true,(24663/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,4,5, false⟩,[74, 42, 122, 137, 48, 113, 85],⟨areaIndex (4,5,6),true,(396571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[73, 103, 8, 22, 74, 130],⟨areaIndex (0,3,7),false,(51999/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,1,2, false⟩,[74, 104, 9, 23, 141, 17],⟨areaIndex (1,2,7),true,(65351/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[75, 105, 10, 24, 138, 110],⟨areaIndex (2,3,7),true,(56703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,5, true⟩,[76, 106, 11, 25, 74, 7, 99],⟨areaIndex (3,5,7),false,(564753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,3, true⟩,[76, 7, 127, 137, 140, 24],⟨areaIndex (0,3,6),true,(194019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[77, 8, 128, 138, 10, 24],⟨areaIndex (0,5,6),true,(2044/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,2,3, true⟩,[78, 9, 129, 139, 80, 111],⟨areaIndex (2,3,6),false,(512117/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,6),false,(512117/1000000)⟩, ⟨areaIndex (0,5,6),true,(2044/15625)⟩, ⟨areaIndex (0,3,6),true,(194019/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(564753/1000000)⟩, ⟨areaIndex (2,3,7),true,(56703/500000)⟩, ⟨areaIndex (1,2,7),true,(65351/500000)⟩,
   ⟨areaIndex (0,3,7),false,(51999/125000)⟩, ⟨areaIndex (4,5,6),true,(396571/1000000)⟩, ⟨areaIndex (5,6,8),true,(24663/200000)⟩,
   ⟨areaIndex (3,4,6),true,(31287/250000)⟩, ⟨areaIndex (2,6,9),true,(149577/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[79, 10, 130, 140, 80, 14],⟨areaIndex (2,4,6),false,(264119/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,3,9, false⟩,[80, 11, 131, 141, 78, 67],⟨areaIndex (3,6,9),false,(53843/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,4,8, false⟩,[81, 12, 132, 142, 137, 21, 15],⟨areaIndex (4,6,8),true,(141347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[79, 97, 135, 138, 147, 47, 25],⟨areaIndex (1,7,8),true,(4623/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[80, 98, 136, 139, 43, 106, 22],⟨areaIndex (3,7,8),true,(15459/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[79, 92, 134, 37, 142, 106, 105],⟨areaIndex (3,4,7),true,(50347/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[79, 10, 129, 11, 126, 26, 15],⟨areaIndex (4,6,7),true,(129009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[77, 14, 126, 127, 130, 1, 25],⟨areaIndex (3,6,7),true,(113717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,1, true⟩,[76, 95, 39, 4, 91, 90],⟨areaIndex (0,1,7),false,(5886/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[77, 96, 40, 5, 134, 110, 109],⟨areaIndex (3,4,7),true,(50811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[21, 109, 47, 31, 38, 87, 85],⟨areaIndex (0,8,9),false,(743191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,3, true⟩,[11, 3, 53, 15, 154, 13],⟨areaIndex (0,3,7),true,(197069/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(197069/1000000)⟩, ⟨areaIndex (0,8,9),false,(743191/1000000)⟩, ⟨areaIndex (3,4,7),true,(50811/500000)⟩,
   ⟨areaIndex (0,1,7),false,(5886/15625)⟩, ⟨areaIndex (3,6,7),true,(113717/1000000)⟩, ⟨areaIndex (4,6,7),true,(129009/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(50347/500000)⟩, ⟨areaIndex (3,7,8),true,(15459/125000)⟩, ⟨areaIndex (1,7,8),true,(4623/25000)⟩,
   ⟨areaIndex (4,6,8),true,(141347/1000000)⟩, ⟨areaIndex (3,6,9),false,(53843/100000)⟩, ⟨areaIndex (2,4,6),false,(264119/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,6), 7,0,4, true⟩,[12, 4, 54, 16, 154, 149, 65],⟨areaIndex (0,4,7),true,(285361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[13, 5, 55, 17, 32, 114, 10],⟨areaIndex (4,7,8),true,(146429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[79, 108, 51, 33, 126, 114, 31],⟨areaIndex (3,8,9),true,(162357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[14, 8, 57, 125, 127, 115, 111],⟨areaIndex (3,7,9),true,(62873/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[80, 2, 122, 126, 127, 53],⟨areaIndex (2,5,7),true,(70653/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[20, 108, 12, 116, 160, 29, 46],⟨areaIndex (0,2,8),true,(91501/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[21, 109, 13, 117, 20, 19, 149],⟨areaIndex (0,6,8),true,(29479/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[22, 110, 14, 118, 133, 2],⟨areaIndex (2,5,8),true,(144517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,5, true⟩,[18, 108, 4, 12, 156, 21, 46],⟨areaIndex (0,5,7),true,(45099/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[19, 109, 5, 13, 59, 2, 46],⟨areaIndex (0,7,8),true,(162967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,1,2, false⟩,[20, 110, 6, 14, 46, 149, 148],⟨areaIndex (1,2,7),true,(66653/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[77, 31, 20, 117, 13, 41, 15],⟨areaIndex (3,7,8),true,(139831/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(139831/1000000)⟩, ⟨areaIndex (1,2,7),true,(66653/500000)⟩, ⟨areaIndex (0,7,8),true,(162967/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(45099/200000)⟩, ⟨areaIndex (2,5,8),true,(144517/1000000)⟩, ⟨areaIndex (0,6,8),true,(29479/250000)⟩,
   ⟨areaIndex (0,2,8),true,(91501/250000)⟩, ⟨areaIndex (2,5,7),true,(70653/500000)⟩, ⟨areaIndex (3,7,9),true,(62873/500000)⟩,
   ⟨areaIndex (3,8,9),true,(162357/1000000)⟩, ⟨areaIndex (4,7,8),true,(146429/1000000)⟩, ⟨areaIndex (0,4,7),true,(285361/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 49,[155, 16],⟨areaIndex (0,2,3),true,(713567/1000000)⟩⟩, .regular ⟨.polynomial 50,[156, 18],⟨areaIndex (0,2,4),true,(728859/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[166, 156, 36],⟨areaIndex (0,2,9),true,(335577/1000000)⟩⟩, .regular ⟨.polynomial 51,[15, 156, 11],⟨areaIndex (0,3,9),true,(83163/200000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 157, 118],⟨areaIndex (0,5,9),true,(82299/200000)⟩⟩, .regular ⟨.polynomial 52,[7, 158, 116],⟨areaIndex (0,8,9),true,(348967/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[7, 74, 140],⟨areaIndex (1,2,4),true,(18341/50000)⟩⟩, .regular ⟨.polynomial 54,[154, 62, 15],⟨areaIndex (1,3,9),true,(336403/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[142, 138, 18],⟨areaIndex (2,4,8),true,(332429/1000000)⟩⟩, .regular ⟨.polynomial 56,[132, 9, 124],⟨areaIndex (3,5,7),true,(325831/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[133, 19, 123],⟨areaIndex (3,5,9),true,(348357/1000000)⟩⟩, .regular ⟨.polynomial 58,[27, 19, 123],⟨areaIndex (3,6,9),true,(332463/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(332463/1000000)⟩, ⟨areaIndex (3,5,9),true,(348357/1000000)⟩, ⟨areaIndex (3,5,7),true,(325831/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(332429/1000000)⟩, ⟨areaIndex (1,3,9),true,(336403/1000000)⟩, ⟨areaIndex (1,2,4),true,(18341/50000)⟩,
   ⟨areaIndex (0,8,9),true,(348967/1000000)⟩, ⟨areaIndex (0,5,9),true,(82299/200000)⟩, ⟨areaIndex (0,3,9),true,(83163/200000)⟩,
   ⟨areaIndex (0,2,9),true,(335577/1000000)⟩, ⟨areaIndex (0,2,4),true,(728859/1000000)⟩, ⟨areaIndex (0,2,3),true,(713567/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 59,[130, 22, 127],⟨areaIndex (4,5,7),true,(332429/1000000)⟩⟩, .regular ⟨.polynomial 60,[12, 172, 19, 174, 117],⟨areaIndex (0,3,8),true,(69919/500000)⟩⟩,
   .regular ⟨.polynomial 61,[13, 168, 178, 10, 117],⟨areaIndex (0,3,6),true,(52663/250000)⟩⟩, .regular ⟨.polynomial 62,[179, 9, 21, 169, 118],⟨areaIndex (0,6,8),true,(33339/250000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 150, 69, 155, 120],⟨areaIndex (2,3,7),true,(11547/100000)⟩⟩, .regular ⟨.polynomial 63,[152, 147, 151, 21, 105],⟨areaIndex (2,5,7),true,(143919/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[72, 9, 177, 11, 122],⟨areaIndex (1,4,8),true,(92489/500000)⟩⟩, .regular ⟨.polynomial 65,[157, 134, 1, 142, 46],⟨areaIndex (2,5,8),true,(144947/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[184, 60, 174, 152, 101],⟨areaIndex (0,5,6),true,(138489/1000000)⟩⟩, .regular ⟨.polynomial 67,[189, 4, 74, 168, 51],⟨areaIndex (1,2,7),true,(72169/500000)⟩⟩,
   .regular ⟨.polynomial 68,[171, 186, 55, 193, 166, 21, 126],⟨areaIndex (1,3,6),true,(13209/125000)⟩⟩, .regular ⟨.polynomial 15,[172, 76, 37, 194, 170, 21, 128],⟨areaIndex (1,4,7),true,(29841/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(29841/200000)⟩, ⟨areaIndex (1,3,6),true,(13209/125000)⟩, ⟨areaIndex (1,2,7),true,(72169/500000)⟩,
   ⟨areaIndex (0,5,6),true,(138489/1000000)⟩, ⟨areaIndex (2,5,8),true,(144947/1000000)⟩, ⟨areaIndex (1,4,8),true,(92489/500000)⟩,
   ⟨areaIndex (2,5,7),true,(143919/1000000)⟩, ⟨areaIndex (2,3,7),true,(11547/100000)⟩, ⟨areaIndex (0,6,8),true,(33339/250000)⟩,
   ⟨areaIndex (0,3,6),true,(52663/250000)⟩, ⟨areaIndex (0,3,8),true,(69919/500000)⟩, ⟨areaIndex (4,5,7),true,(332429/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 69,[173, 21, 148, 195, 16, 22, 129],⟨areaIndex (1,4,9),true,(365347/1000000)⟩⟩, .regular ⟨.polynomial 17,[189, 1, 180, 18, 78, 169, 134],⟨areaIndex (2,6,7),true,(64901/500000)⟩⟩,
   .regular ⟨.polynomial 18,[190, 1, 180, 19, 23, 170, 135],⟨areaIndex (2,6,9),true,(42501/250000)⟩⟩, .regular ⟨.polynomial 70,[12, 161, 43, 25, 182, 166, 50],⟨areaIndex (0,3,7),true,(214841/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[164, 39, 24, 162, 25, 42, 133],⟨areaIndex (4,7,9),true,(58799/500000)⟩⟩, .regular ⟨.polynomial 26,[168, 184, 190, 3, 27, 45, 134],⟨areaIndex (4,6,7),true,(135089/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[175, 142, 173, 1, 174, 144, 108],⟨areaIndex (1,7,9),true,(60473/500000)⟩⟩, .regular ⟨.polynomial 72,[170, 145, 158, 160, 166, 39, 66],⟨areaIndex (4,7,9),true,(58947/500000)⟩⟩,
   .regular ⟨.polynomial 73,[137, 29, 122],⟨areaIndex (0,3,9),false,(37489/50000)⟩⟩, .regular ⟨.polynomial 74,[197, 12, 165],⟨areaIndex (0,2,5),true,(324489/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[198, 189, 8],⟨areaIndex (0,2,7),true,(157901/500000)⟩⟩, .regular ⟨.polynomial 31,[199, 189, 8],⟨areaIndex (0,2,9),true,(89001/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(89001/250000)⟩, ⟨areaIndex (0,2,7),true,(157901/500000)⟩, ⟨areaIndex (0,2,5),true,(324489/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(37489/50000)⟩, ⟨areaIndex (4,7,9),true,(58947/500000)⟩, ⟨areaIndex (1,7,9),true,(60473/500000)⟩,
   ⟨areaIndex (4,6,7),true,(135089/1000000)⟩, ⟨areaIndex (4,7,9),true,(58799/500000)⟩, ⟨areaIndex (0,3,7),true,(214841/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(42501/250000)⟩, ⟨areaIndex (2,6,7),true,(64901/500000)⟩, ⟨areaIndex (1,4,9),true,(365347/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 32,[8, 189, 44],⟨areaIndex (0,3,9),true,(433587/1000000)⟩⟩, .regular ⟨.polynomial 75,[48, 190, 5],⟨areaIndex (0,4,9),true,(99251/200000)⟩⟩,
   .regular ⟨.polynomial 36,[16, 14, 172],⟨areaIndex (1,2,4),true,(386543/1000000)⟩⟩, .regular ⟨.polynomial 76,[15, 8, 7],⟨areaIndex (1,4,9),true,(77609/200000)⟩⟩,
   .regular ⟨.polynomial 38,[23, 170, 40],⟨areaIndex (2,3,8),true,(348301/1000000)⟩⟩, .regular ⟨.polynomial 39,[175, 15, 11],⟨areaIndex (2,4,6),true,(357891/1000000)⟩⟩,
   .support 46 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [33, 127] ⟨areaIndex (4,8,9),true,(93067/500000)⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,3,4, false⟩,[58, 183, 198, 212, 204, 192, 57],⟨areaIndex (3,4,6),true,(65037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,4,5, false⟩,[59, 184, 199, 213, 124, 189, 31],⟨areaIndex (4,5,6),true,(51123/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,5,8, true⟩,[60, 185, 200, 214, 201, 187, 160],⟨areaIndex (5,6,8),true,(30961/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[150, 180, 57, 11, 151, 207],⟨areaIndex (0,3,7),false,(397181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,1,2, false⟩,[151, 181, 58, 12, 218, 8],⟨areaIndex (1,2,7),true,(148279/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(148279/1000000)⟩, ⟨areaIndex (0,3,7),false,(397181/1000000)⟩, ⟨areaIndex (5,6,8),true,(30961/250000)⟩,
   ⟨areaIndex (4,5,6),true,(51123/125000)⟩, ⟨areaIndex (3,4,6),true,(65037/500000)⟩, ⟨areaIndex (4,8,9),true,(93067/500000)⟩,
   ⟨areaIndex (2,4,6),true,(357891/1000000)⟩, ⟨areaIndex (2,3,8),true,(348301/1000000)⟩, ⟨areaIndex (1,4,9),true,(77609/200000)⟩,
   ⟨areaIndex (1,2,4),true,(386543/1000000)⟩, ⟨areaIndex (0,4,9),true,(99251/200000)⟩, ⟨areaIndex (0,3,9),true,(433587/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[152, 182, 59, 13, 47, 187],⟨areaIndex (2,3,7),true,(58849/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,5, true⟩,[153, 183, 60, 14, 151, 84, 176],⟨areaIndex (3,5,7),false,(545943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, true⟩,[154, 184, 61, 15, 150, 139],⟨areaIndex (4,5,7),false,(138657/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,3, true⟩,[154, 24, 205, 215, 50, 14],⟨areaIndex (0,3,6),true,(213967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,4, true⟩,[155, 25, 206, 216, 50, 14],⟨areaIndex (0,4,6),true,(57127/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,3,9, false⟩,[156, 26, 207, 217, 20, 143],⟨areaIndex (3,6,9),false,(8047/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,4,8, false⟩,[157, 27, 208, 218, 213, 45, 11],⟨areaIndex (4,6,8),true,(155029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[68, 166, 208, 57, 162, 161],⟨areaIndex (0,1,7),false,(47071/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[153, 7, 203, 8, 200, 14, 12],⟨areaIndex (4,6,7),true,(68209/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[151, 12, 200, 201, 204, 71, 47],⟨areaIndex (3,6,7),true,(118471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[152, 176, 200, 39, 205, 72, 48],⟨areaIndex (3,7,8),true,(35927/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[94, 182, 39, 18, 23, 26, 158],⟨areaIndex (0,8,9),false,(183139/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(183139/250000)⟩, ⟨areaIndex (3,7,8),true,(35927/250000)⟩, ⟨areaIndex (3,6,7),true,(118471/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(68209/500000)⟩, ⟨areaIndex (0,1,7),false,(47071/125000)⟩, ⟨areaIndex (4,6,8),true,(155029/1000000)⟩,
   ⟨areaIndex (3,6,9),false,(8047/15625)⟩, ⟨areaIndex (0,4,6),true,(57127/250000)⟩, ⟨areaIndex (0,3,6),true,(213967/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(138657/250000)⟩, ⟨areaIndex (3,5,7),false,(545943/1000000)⟩, ⟨areaIndex (2,3,7),true,(58849/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,6), 7,0,4, true⟩,[84, 2, 34, 11, 58, 221, 7],⟨areaIndex (0,4,7),true,(304921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,8, true⟩,[85, 3, 35, 12, 67, 47, 45],⟨areaIndex (0,7,8),true,(94409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[86, 4, 36, 13, 53, 187, 7],⟨areaIndex (4,7,8),true,(40661/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[152, 181, 43, 54, 199, 187, 52],⟨areaIndex (3,8,9),true,(189291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[87, 7, 38, 198, 200, 188, 52],⟨areaIndex (3,7,9),true,(135159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[153, 2, 195, 199, 200, 45],⟨areaIndex (2,5,7),true,(17999/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[16, 181, 7, 189, 204, 0],⟨areaIndex (2,5,8),true,(149953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,5, true⟩,[13, 179, 2, 9, 227, 46, 62],⟨areaIndex (0,5,7),true,(240771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[146, 22, 13, 186, 82, 58, 10],⟨areaIndex (3,7,8),true,(76923/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[18, 184, 6, 187, 67, 35, 34],⟨areaIndex (0,2,8),true,(38761/100000)⟩⟩,
   .regular ⟨.polynomial 49,[225, 12],⟨areaIndex (0,2,3),true,(718321/1000000)⟩⟩, .regular ⟨.polynomial 50,[226, 14],⟨areaIndex (0,2,4),true,(184067/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(184067/250000)⟩, ⟨areaIndex (0,2,3),true,(718321/1000000)⟩, ⟨areaIndex (0,2,8),true,(38761/100000)⟩,
   ⟨areaIndex (3,7,8),true,(76923/500000)⟩, ⟨areaIndex (0,5,7),true,(240771/1000000)⟩, ⟨areaIndex (2,5,8),true,(149953/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(17999/125000)⟩, ⟨areaIndex (3,7,9),true,(135159/1000000)⟩, ⟨areaIndex (3,8,9),true,(189291/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(40661/250000)⟩, ⟨areaIndex (0,7,8),true,(94409/500000)⟩, ⟨areaIndex (0,4,7),true,(304921/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 77,[241, 20, 49],⟨areaIndex (0,1,3),true,(412639/1000000)⟩⟩, .regular ⟨.polynomial 51,[45, 226, 8],⟨areaIndex (0,3,9),true,(443/1000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 227, 188],⟨areaIndex (0,5,9),true,(426771/1000000)⟩⟩, .regular ⟨.polynomial 52,[13, 228, 186],⟨areaIndex (0,8,9),true,(187409/500000)⟩⟩,
   .regular ⟨.polynomial 53,[28, 52, 210],⟨areaIndex (1,2,4),true,(97621/250000)⟩⟩, .regular ⟨.polynomial 55,[211, 207, 14],⟨areaIndex (2,4,8),true,(87161/250000)⟩⟩,
   .regular ⟨.polynomial 56,[201, 9, 193],⟨areaIndex (3,5,7),true,(169923/500000)⟩⟩, .regular ⟨.polynomial 57,[202, 15, 192],⟨areaIndex (3,5,9),true,(375291/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[22, 15, 192],⟨areaIndex (3,6,9),true,(34663/100000)⟩⟩, .regular ⟨.polynomial 59,[199, 18, 196],⟨areaIndex (4,5,7),true,(87161/250000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 241, 12, 243, 186],⟨areaIndex (0,3,8),true,(2883/20000)⟩⟩, .regular ⟨.polynomial 61,[12, 237, 247, 9, 186],⟨areaIndex (0,3,6),true,(216609/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(216609/1000000)⟩, ⟨areaIndex (0,3,8),true,(2883/20000)⟩, ⟨areaIndex (4,5,7),true,(87161/250000)⟩,
   ⟨areaIndex (3,6,9),true,(34663/100000)⟩, ⟨areaIndex (3,5,9),true,(375291/1000000)⟩, ⟨areaIndex (3,5,7),true,(169923/500000)⟩,
   ⟨areaIndex (2,4,8),true,(87161/250000)⟩, ⟨areaIndex (1,2,4),true,(97621/250000)⟩, ⟨areaIndex (0,8,9),true,(187409/500000)⟩,
   ⟨areaIndex (0,5,9),true,(426771/1000000)⟩, ⟨areaIndex (0,3,9),true,(443/1000)⟩, ⟨areaIndex (0,1,3),true,(412639/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 78,[50, 238, 248, 9, 187],⟨areaIndex (0,5,6),true,(1121/8000)⟩⟩, .regular ⟨.polynomial 62,[249, 9, 15, 239, 188],⟨areaIndex (0,6,8),true,(2222/15625)⟩⟩,
   .regular ⟨.polynomial 10,[15, 220, 51, 225, 190],⟨areaIndex (2,3,7),true,(118199/1000000)⟩⟩, .regular ⟨.polynomial 63,[222, 217, 221, 20, 175],⟨areaIndex (2,5,7),true,(36213/250000)⟩⟩,
   .regular ⟨.polynomial 65,[226, 203, 0, 211, 38],⟨areaIndex (2,5,8),true,(1501/10000)⟩⟩, .regular ⟨.polynomial 67,[257, 2, 54, 236, 42],⟨areaIndex (1,2,7),true,(78487/500000)⟩⟩,
   .regular ⟨.polynomial 68,[239, 254, 46, 261, 234, 19, 194],⟨areaIndex (1,3,6),true,(106693/1000000)⟩⟩, .regular ⟨.polynomial 15,[240, 56, 105, 262, 238, 19, 196],⟨areaIndex (1,4,7),true,(153221/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[256, 0, 247, 15, 57, 236, 201],⟨areaIndex (2,6,7),true,(136849/1000000)⟩⟩, .regular ⟨.polynomial 18,[257, 53, 247, 16, 57, 237, 202],⟨areaIndex (2,6,9),true,(180639/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[10, 228, 36, 22, 249, 233, 117],⟨areaIndex (0,3,7),true,(224111/1000000)⟩⟩, .regular ⟨.polynomial 71,[231, 34, 21, 229, 59, 109, 200],⟨areaIndex (4,7,9),true,(31301/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(31301/250000)⟩, ⟨areaIndex (0,3,7),true,(224111/1000000)⟩, ⟨areaIndex (2,6,9),true,(180639/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(136849/1000000)⟩, ⟨areaIndex (1,4,7),true,(153221/1000000)⟩, ⟨areaIndex (1,3,6),true,(106693/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(78487/500000)⟩, ⟨areaIndex (2,5,8),true,(1501/10000)⟩, ⟨areaIndex (2,5,7),true,(36213/250000)⟩,
   ⟨areaIndex (2,3,7),true,(118199/1000000)⟩, ⟨areaIndex (0,6,8),true,(2222/15625)⟩, ⟨areaIndex (0,5,6),true,(1121/8000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 79,[23, 211, 243, 252, 264, 219, 49],⟨areaIndex (1,5,8),true,(38071/200000)⟩⟩, .regular ⟨.polynomial 26,[236, 252, 258, 4, 25, 39, 202],⟨areaIndex (4,6,7),true,(141529/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[243, 210, 241, 2, 242, 212, 176],⟨areaIndex (1,7,9),true,(121963/1000000)⟩⟩, .regular ⟨.polynomial 73,[204, 63, 189],⟨areaIndex (0,3,9),false,(729353/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[264, 15, 232],⟨areaIndex (0,2,5),true,(2609/8000)⟩⟩, .regular ⟨.polynomial 30,[265, 256, 8],⟨areaIndex (0,2,7),true,(322849/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[266, 256, 8],⟨areaIndex (0,2,9),true,(366639/1000000)⟩⟩, .regular ⟨.polynomial 80,[20, 259, 226],⟨areaIndex (0,3,5),true,(14339/40000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 257, 39],⟨areaIndex (0,3,9),true,(45227/100000)⟩⟩, .regular ⟨.polynomial 75,[44, 258, 9],⟨areaIndex (0,4,9),true,(837/1600)⟩⟩,
   .regular ⟨.polynomial 36,[16, 14, 240],⟨areaIndex (1,2,4),true,(80639/200000)⟩⟩, .regular ⟨.polynomial 76,[15, 8, 11],⟨areaIndex (1,4,9),true,(100097/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(100097/250000)⟩, ⟨areaIndex (1,2,4),true,(80639/200000)⟩, ⟨areaIndex (0,4,9),true,(837/1600)⟩,
   ⟨areaIndex (0,3,9),true,(45227/100000)⟩, ⟨areaIndex (0,3,5),true,(14339/40000)⟩, ⟨areaIndex (0,2,9),true,(366639/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(322849/1000000)⟩, ⟨areaIndex (0,2,5),true,(2609/8000)⟩, ⟨areaIndex (0,3,9),false,(729353/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(121963/1000000)⟩, ⟨areaIndex (4,6,7),true,(141529/1000000)⟩, ⟨areaIndex (1,5,8),true,(38071/200000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 38,[21, 238, 39],⟨areaIndex (2,3,8),true,(73009/200000)⟩⟩, .support 46 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [31, 194] ⟨areaIndex (4,8,9),true,(195213/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,3,4, false⟩,[54, 250, 265, 279, 271, 259, 124],⟨areaIndex (3,4,6),true,(32521/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,4,5, false⟩,[55, 251, 266, 280, 191, 256, 29],⟨areaIndex (4,5,6),true,(16521/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,5,8, true⟩,[56, 252, 267, 281, 268, 15, 227],⟨areaIndex (5,6,8),true,(124039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[217, 247, 52, 11, 218, 274],⟨areaIndex (0,3,7),false,(97297/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,1,2, false⟩,[218, 248, 53, 12, 285, 7],⟨areaIndex (1,2,7),true,(157467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[219, 249, 54, 13, 44, 254],⟨areaIndex (2,3,7),true,(59573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, true⟩,[220, 250, 55, 14, 216, 205],⟨areaIndex (4,5,7),false,(547581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,3, true⟩,[220, 23, 271, 281, 46, 12],⟨areaIndex (0,3,6),true,(109169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,4, true⟩,[221, 24, 272, 282, 46, 12],⟨areaIndex (0,4,6),true,(117451/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[222, 25, 273, 283, 18, 44],⟨areaIndex (0,5,6),true,(14043/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(14043/100000)⟩, ⟨areaIndex (0,4,6),true,(117451/500000)⟩, ⟨areaIndex (0,3,6),true,(109169/500000)⟩,
   ⟨areaIndex (4,5,7),false,(547581/1000000)⟩, ⟨areaIndex (2,3,7),true,(59573/500000)⟩, ⟨areaIndex (1,2,7),true,(157467/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(97297/250000)⟩, ⟨areaIndex (5,6,8),true,(124039/1000000)⟩, ⟨areaIndex (4,5,6),true,(16521/40000)⟩,
   ⟨areaIndex (3,4,6),true,(32521/250000)⟩, ⟨areaIndex (4,8,9),true,(195213/1000000)⟩, ⟨areaIndex (2,3,8),true,(73009/200000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 6,3,9, false⟩,[223, 26, 274, 284, 20, 210],⟨areaIndex (3,6,9),false,(502201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,4,8, false⟩,[224, 27, 275, 285, 280, 43, 11],⟨areaIndex (4,6,8),true,(159747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[62, 233, 275, 60, 229, 228],⟨areaIndex (0,1,7),false,(375739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[217, 11, 266, 267, 270, 137, 44],⟨areaIndex (3,6,7),true,(2399/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[159, 247, 35, 15, 21, 24, 223],⟨areaIndex (0,8,9),false,(145469/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,4, true⟩,[149, 1, 32, 9, 53, 286, 6],⟨areaIndex (0,4,7),true,(155003/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,8, true⟩,[150, 2, 33, 10, 56, 43, 40],⟨areaIndex (0,7,8),true,(40041/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[151, 3, 34, 11, 49, 252, 5],⟨areaIndex (4,7,8),true,(84203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[217, 246, 39, 50, 264, 252, 48],⟨areaIndex (3,8,9),true,(204639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[152, 31, 36, 263, 265, 253, 48],⟨areaIndex (3,7,9),true,(137653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,5, true⟩,[9, 242, 0, 6, 26, 10, 55],⟨areaIndex (0,5,7),true,(623/2500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[209, 18, 9, 249, 145, 52, 7],⟨areaIndex (3,7,8),true,(158783/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(158783/1000000)⟩, ⟨areaIndex (0,5,7),true,(623/2500)⟩, ⟨areaIndex (3,7,9),true,(137653/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(204639/1000000)⟩, ⟨areaIndex (4,7,8),true,(84203/500000)⟩, ⟨areaIndex (0,7,8),true,(40041/200000)⟩,
   ⟨areaIndex (0,4,7),true,(155003/500000)⟩, ⟨areaIndex (0,8,9),false,(145469/200000)⟩, ⟨areaIndex (3,6,7),true,(2399/20000)⟩,
   ⟨areaIndex (0,1,7),false,(375739/1000000)⟩, ⟨areaIndex (4,6,8),true,(159747/1000000)⟩, ⟨areaIndex (3,6,9),false,(502201/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[15, 247, 4, 250, 60, 31, 30],⟨areaIndex (0,2,8),true,(39407/100000)⟩⟩, .regular ⟨.polynomial 49,[288, 9],⟨areaIndex (0,2,3),true,(3599/5000)⟩⟩,
   .regular ⟨.polynomial 50,[289, 36],⟨areaIndex (0,2,4),true,(741379/1000000)⟩⟩, .regular ⟨.polynomial 77,[304, 17, 44],⟨areaIndex (0,1,3),true,(418031/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[300, 16, 268],⟨areaIndex (0,2,5),true,(32643/100000)⟩⟩, .regular ⟨.polynomial 51,[42, 290, 7],⟨areaIndex (0,3,9),true,(113691/250000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 291, 252],⟨areaIndex (0,5,9),true,(272/625)⟩⟩, .regular ⟨.polynomial 52,[12, 292, 250],⟨areaIndex (0,8,9),true,(77241/200000)⟩⟩,
   .regular ⟨.polynomial 53,[25, 48, 274],⟨areaIndex (1,2,4),true,(50461/125000)⟩⟩, .regular ⟨.polynomial 55,[275, 271, 13],⟨areaIndex (2,4,8),true,(177203/500000)⟩⟩,
   .regular ⟨.polynomial 56,[265, 10, 257],⟨areaIndex (3,5,7),true,(344783/1000000)⟩⟩, .regular ⟨.polynomial 57,[266, 14, 256],⟨areaIndex (3,5,9),true,(390639/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(390639/1000000)⟩, ⟨areaIndex (3,5,7),true,(344783/1000000)⟩, ⟨areaIndex (2,4,8),true,(177203/500000)⟩,
   ⟨areaIndex (1,2,4),true,(50461/125000)⟩, ⟨areaIndex (0,8,9),true,(77241/200000)⟩, ⟨areaIndex (0,5,9),true,(272/625)⟩,
   ⟨areaIndex (0,3,9),true,(113691/250000)⟩, ⟨areaIndex (0,2,5),true,(32643/100000)⟩, ⟨areaIndex (0,1,3),true,(418031/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(741379/1000000)⟩, ⟨areaIndex (0,2,3),true,(3599/5000)⟩, ⟨areaIndex (0,2,8),true,(39407/100000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 58,[20, 14, 256],⟨areaIndex (3,6,9),true,(350603/1000000)⟩⟩, .regular ⟨.polynomial 59,[263, 17, 260],⟨areaIndex (4,5,7),true,(177203/500000)⟩⟩,
   .regular ⟨.polynomial 60,[12, 305, 13, 307, 250],⟨areaIndex (0,3,8),true,(72723/500000)⟩⟩, .regular ⟨.polynomial 61,[13, 301, 311, 9, 250],⟨areaIndex (0,3,6),true,(219079/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[11, 302, 312, 9, 251],⟨areaIndex (0,5,6),true,(142059/1000000)⟩⟩, .regular ⟨.polynomial 62,[313, 9, 16, 303, 252],⟨areaIndex (0,6,8),true,(2274/15625)⟩⟩,
   .regular ⟨.polynomial 10,[16, 284, 48, 289, 254],⟨areaIndex (2,3,7),true,(59651/500000)⟩⟩, .regular ⟨.polynomial 11,[16, 287, 48, 290, 256],⟨areaIndex (2,4,9),true,(66529/500000)⟩⟩,
   .regular ⟨.polynomial 82,[15, 288, 49, 290, 257],⟨areaIndex (2,5,9),true,(355611/1000000)⟩⟩, .regular ⟨.polynomial 67,[321, 2, 51, 300, 39],⟨areaIndex (1,2,7),true,(10167/62500)⟩⟩,
   .regular ⟨.polynomial 68,[303, 318, 43, 325, 298, 20, 258],⟨areaIndex (1,3,6),true,(2137/20000)⟩⟩, .regular ⟨.polynomial 15,[304, 53, 169, 326, 302, 20, 260],⟨areaIndex (1,4,7),true,(19393/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(19393/125000)⟩, ⟨areaIndex (1,3,6),true,(2137/20000)⟩, ⟨areaIndex (1,2,7),true,(10167/62500)⟩,
   ⟨areaIndex (2,5,9),true,(355611/1000000)⟩, ⟨areaIndex (2,4,9),true,(66529/500000)⟩, ⟨areaIndex (2,3,7),true,(59651/500000)⟩,
   ⟨areaIndex (0,6,8),true,(2274/15625)⟩, ⟨areaIndex (0,5,6),true,(142059/1000000)⟩, ⟨areaIndex (0,3,6),true,(219079/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(72723/500000)⟩, ⟨areaIndex (4,5,7),true,(177203/500000)⟩, ⟨areaIndex (3,6,9),true,(350603/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 17,[320, 0, 311, 15, 54, 300, 265],⟨areaIndex (2,6,7),true,(7019/50000)⟩⟩, .regular ⟨.polynomial 18,[321, 49, 311, 16, 54, 301, 266],⟨areaIndex (2,6,9),true,(186399/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[10, 292, 34, 23, 313, 297, 181],⟨areaIndex (0,3,7),true,(28471/125000)⟩⟩, .regular ⟨.polynomial 71,[295, 33, 21, 293, 56, 173, 264],⟨areaIndex (4,7,9),true,(6417/50000)⟩⟩,
   .regular ⟨.polynomial 83,[16, 18, 7, 285, 296, 278, 195],⟨areaIndex (4,8,9),true,(198639/1000000)⟩⟩, .regular ⟨.polynomial 79,[25, 276, 308, 317, 329, 284, 47],⟨areaIndex (1,5,8),true,(195553/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[28, 275, 298, 318, 59, 285, 62],⟨areaIndex (2,5,8),true,(77001/500000)⟩⟩, .regular ⟨.polynomial 26,[302, 318, 324, 6, 28, 39, 268],⟨areaIndex (4,6,7),true,(28839/200000)⟩⟩,
   .regular ⟨.polynomial 28,[309, 276, 307, 4, 308, 278, 242],⟨areaIndex (1,7,9),true,(61191/500000)⟩⟩, .regular ⟨.polynomial 73,[270, 62, 255],⟨areaIndex (0,3,9),false,(359359/500000)⟩⟩,
   .regular ⟨.polynomial 74,[330, 17, 298],⟨areaIndex (0,2,5),true,(328059/1000000)⟩⟩, .regular ⟨.polynomial 30,[331, 322, 10],⟨areaIndex (0,2,7),true,(16319/50000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(16319/50000)⟩, ⟨areaIndex (0,2,5),true,(328059/1000000)⟩, ⟨areaIndex (0,3,9),false,(359359/500000)⟩,
   ⟨areaIndex (1,7,9),true,(61191/500000)⟩, ⟨areaIndex (4,6,7),true,(28839/200000)⟩, ⟨areaIndex (2,5,8),true,(77001/500000)⟩,
   ⟨areaIndex (1,5,8),true,(195553/1000000)⟩, ⟨areaIndex (4,8,9),true,(198639/1000000)⟩, ⟨areaIndex (4,7,9),true,(6417/50000)⟩,
   ⟨areaIndex (0,3,7),true,(28471/125000)⟩, ⟨areaIndex (2,6,9),true,(186399/1000000)⟩, ⟨areaIndex (2,6,7),true,(7019/50000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 31,[332, 322, 10],⟨areaIndex (0,2,9),true,(372399/1000000)⟩⟩, .regular ⟨.polynomial 80,[22, 325, 292],⟨areaIndex (0,3,5),true,(359771/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 323, 40],⟨areaIndex (0,3,9),true,(458421/1000000)⟩⟩, .regular ⟨.polynomial 75,[45, 324, 11],⟨areaIndex (0,4,9),true,(265673/500000)⟩⟩,
   .regular ⟨.polynomial 36,[18, 16, 306],⟨areaIndex (1,2,4),true,(6419/15625)⟩⟩, .regular ⟨.polynomial 76,[17, 8, 13],⟨areaIndex (1,4,9),true,(202933/500000)⟩⟩,
   .regular ⟨.polynomial 38,[23, 304, 42],⟨areaIndex (2,3,8),true,(74217/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,3,4, false⟩,[52, 315, 330, 344, 336, 324, 189],⟨areaIndex (3,4,6),true,(130147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,4,5, false⟩,[53, 316, 331, 345, 256, 321, 30],⟨areaIndex (4,5,6),true,(103671/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,5,8, true⟩,[54, 317, 332, 346, 333, 15, 292],⟨areaIndex (5,6,8),true,(62697/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[282, 312, 52, 10, 283, 339],⟨areaIndex (0,3,7),false,(192591/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,4, false⟩,[283, 313, 53, 11, 283],⟨areaIndex (0,4,7),false,(462197/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(462197/1000000)⟩, ⟨areaIndex (0,3,7),false,(192591/500000)⟩, ⟨areaIndex (5,6,8),true,(62697/500000)⟩,
   ⟨areaIndex (4,5,6),true,(103671/250000)⟩, ⟨areaIndex (3,4,6),true,(130147/1000000)⟩, ⟨areaIndex (2,3,8),true,(74217/200000)⟩,
   ⟨areaIndex (1,4,9),true,(202933/500000)⟩, ⟨areaIndex (1,2,4),true,(6419/15625)⟩, ⟨areaIndex (0,4,9),true,(265673/500000)⟩,
   ⟨areaIndex (0,3,9),true,(458421/1000000)⟩, ⟨areaIndex (0,3,5),true,(359771/1000000)⟩, ⟨areaIndex (0,2,9),true,(372399/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[284, 314, 54, 12, 46, 319],⟨areaIndex (2,3,7),true,(3743/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, true⟩,[285, 315, 55, 13, 281, 270],⟨areaIndex (4,5,7),false,(10881/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,3, true⟩,[285, 24, 336, 346, 48, 11],⟨areaIndex (0,3,6),true,(219761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,4, true⟩,[286, 25, 337, 347, 48, 11],⟨areaIndex (0,4,6),true,(59347/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[287, 26, 338, 348, 17, 45],⟨areaIndex (0,5,6),true,(142363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[288, 27, 339, 349, 289, 33],⟨areaIndex (2,4,6),false,(65987/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,3,9, false⟩,[289, 28, 340, 350, 20, 276],⟨areaIndex (3,6,9),false,(247767/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,4,8, false⟩,[290, 29, 341, 351, 346, 45, 26],⟨areaIndex (4,6,8),true,(161461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[63, 299, 341, 61, 295, 294],⟨areaIndex (0,1,7),false,(375323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[283, 12, 332, 333, 336, 203, 46],⟨areaIndex (3,6,7),true,(12047/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[225, 313, 27, 15, 21, 24, 289],⟨areaIndex (0,8,9),false,(7243/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,4, true⟩,[215, 1, 34, 10, 56, 352, 7],⟨areaIndex (0,4,7),true,(156239/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(156239/500000)⟩, ⟨areaIndex (0,8,9),false,(7243/10000)⟩, ⟨areaIndex (3,6,7),true,(12047/100000)⟩,
   ⟨areaIndex (0,1,7),false,(375323/1000000)⟩, ⟨areaIndex (4,6,8),true,(161461/1000000)⟩, ⟨areaIndex (3,6,9),false,(247767/500000)⟩,
   ⟨areaIndex (2,4,6),false,(65987/125000)⟩, ⟨areaIndex (0,5,6),true,(142363/1000000)⟩, ⟨areaIndex (0,4,6),true,(59347/250000)⟩,
   ⟨areaIndex (0,3,6),true,(219761/1000000)⟩, ⟨areaIndex (4,5,7),false,(10881/20000)⟩, ⟨areaIndex (2,3,7),true,(3743/31250)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[216, 2, 35, 11, 50, 317, 4],⟨areaIndex (4,7,8),true,(21313/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[282, 311, 30, 51, 329, 317, 49],⟨areaIndex (3,8,9),true,(106327/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[8, 30, 37, 328, 330, 318, 49],⟨areaIndex (3,7,9),true,(69191/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,5, true⟩,[8, 307, 0, 5, 25, 10, 56],⟨areaIndex (0,5,7),true,(254357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[9, 308, 1, 6, 49, 46, 56],⟨areaIndex (0,7,8),true,(102001/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[275, 19, 9, 315, 211, 54, 7],⟨areaIndex (3,7,8),true,(32117/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[16, 313, 5, 316, 63, 31, 30],⟨areaIndex (0,2,8),true,(198923/500000)⟩⟩, .regular ⟨.polynomial 49,[354, 9],⟨areaIndex (0,2,3),true,(2251/3125)⟩⟩,
   .regular ⟨.polynomial 50,[355, 36],⟨areaIndex (0,2,4),true,(148809/200000)⟩⟩, .regular ⟨.polynomial 77,[370, 18, 46],⟨areaIndex (0,1,3),true,(419611/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[366, 17, 334],⟨areaIndex (0,2,5),true,(328363/1000000)⟩⟩, .regular ⟨.polynomial 51,[44, 356, 8],⟨areaIndex (0,3,9),true,(9183/20000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(9183/20000)⟩, ⟨areaIndex (0,2,5),true,(328363/1000000)⟩, ⟨areaIndex (0,1,3),true,(419611/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(148809/200000)⟩, ⟨areaIndex (0,2,3),true,(2251/3125)⟩, ⟨areaIndex (0,2,8),true,(198923/500000)⟩,
   ⟨areaIndex (3,7,8),true,(32117/200000)⟩, ⟨areaIndex (0,7,8),true,(102001/500000)⟩, ⟨areaIndex (0,5,7),true,(254357/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(69191/500000)⟩, ⟨areaIndex (3,8,9),true,(106327/500000)⟩, ⟨areaIndex (4,7,8),true,(21313/125000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 4,[8, 357, 318],⟨areaIndex (0,5,9),true,(440357/1000000)⟩⟩, .regular ⟨.polynomial 52,[8, 358, 316],⟨areaIndex (0,8,9),true,(195001/500000)⟩⟩,
   .regular ⟨.polynomial 55,[340, 336, 13],⟨areaIndex (2,4,8),true,(44563/125000)⟩⟩, .regular ⟨.polynomial 56,[330, 9, 322],⟨areaIndex (3,5,7),true,(69317/200000)⟩⟩,
   .regular ⟨.polynomial 57,[331, 14, 321],⟨areaIndex (3,5,9),true,(199327/500000)⟩⟩, .regular ⟨.polynomial 58,[19, 14, 321],⟨areaIndex (3,6,9),true,(87963/250000)⟩⟩,
   .regular ⟨.polynomial 59,[328, 17, 325],⟨areaIndex (4,5,7),true,(44563/125000)⟩⟩, .regular ⟨.polynomial 60,[11, 370, 12, 372, 315],⟨areaIndex (0,3,8),true,(146167/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[12, 366, 376, 8, 315],⟨areaIndex (0,3,6),true,(109997/500000)⟩⟩, .regular ⟨.polynomial 78,[10, 367, 377, 8, 316],⟨areaIndex (0,5,6),true,(143381/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[378, 8, 15, 368, 317],⟨areaIndex (0,6,8),true,(146949/1000000)⟩⟩, .regular ⟨.polynomial 10,[15, 349, 47, 354, 319],⟨areaIndex (2,3,7),true,(119831/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(119831/1000000)⟩, ⟨areaIndex (0,6,8),true,(146949/1000000)⟩, ⟨areaIndex (0,5,6),true,(143381/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(109997/500000)⟩, ⟨areaIndex (0,3,8),true,(146167/1000000)⟩, ⟨areaIndex (4,5,7),true,(44563/125000)⟩,
   ⟨areaIndex (3,6,9),true,(87963/250000)⟩, ⟨areaIndex (3,5,9),true,(199327/500000)⟩, ⟨areaIndex (3,5,7),true,(69317/200000)⟩,
   ⟨areaIndex (2,4,8),true,(44563/125000)⟩, ⟨areaIndex (0,8,9),true,(195001/500000)⟩, ⟨areaIndex (0,5,9),true,(440357/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 11,[15, 352, 47, 355, 321],⟨areaIndex (2,4,9),true,(134159/1000000)⟩⟩, .regular ⟨.polynomial 82,[14, 353, 48, 355, 322],⟨areaIndex (2,5,9),true,(180423/500000)⟩⟩,
   .regular ⟨.polynomial 84,[386, 352, 50, 62, 38],⟨areaIndex (1,2,7),true,(165693/1000000)⟩⟩, .regular ⟨.polynomial 85,[387, 24, 372, 366, 40],⟨areaIndex (1,7,9),true,(1917/15625)⟩⟩,
   .regular ⟨.polynomial 68,[369, 384, 44, 391, 364, 20, 324],⟨areaIndex (1,3,6),true,(106911/1000000)⟩⟩, .regular ⟨.polynomial 15,[370, 53, 235, 392, 368, 20, 326],⟨areaIndex (1,4,7),true,(156119/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[386, 0, 377, 49, 54, 366, 331],⟨areaIndex (2,6,7),true,(17779/125000)⟩⟩, .regular ⟨.polynomial 18,[387, 49, 377, 50, 54, 367, 332],⟨areaIndex (2,6,9),true,(47331/250000)⟩⟩,
   .regular ⟨.polynomial 70,[11, 358, 34, 23, 379, 363, 38],⟨areaIndex (0,3,7),true,(28677/125000)⟩⟩, .regular ⟨.polynomial 71,[361, 33, 21, 359, 56, 239, 330],⟨areaIndex (4,7,9),true,(32447/250000)⟩⟩,
   .regular ⟨.polynomial 83,[17, 19, 8, 351, 362, 344, 261],⟨areaIndex (4,8,9),true,(203229/1000000)⟩⟩, .regular ⟨.polynomial 79,[25, 342, 374, 383, 395, 350, 48],⟨areaIndex (1,5,8),true,(197969/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(197969/1000000)⟩, ⟨areaIndex (4,8,9),true,(203229/1000000)⟩, ⟨areaIndex (4,7,9),true,(32447/250000)⟩,
   ⟨areaIndex (0,3,7),true,(28677/125000)⟩, ⟨areaIndex (2,6,9),true,(47331/250000)⟩, ⟨areaIndex (2,6,7),true,(17779/125000)⟩,
   ⟨areaIndex (1,4,7),true,(156119/1000000)⟩, ⟨areaIndex (1,3,6),true,(106911/1000000)⟩, ⟨areaIndex (1,7,9),true,(1917/15625)⟩,
   ⟨areaIndex (1,2,7),true,(165693/1000000)⟩, ⟨areaIndex (2,5,9),true,(180423/500000)⟩, ⟨areaIndex (2,4,9),true,(134159/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 22,[28, 341, 364, 384, 59, 351, 62],⟨areaIndex (2,5,8),true,(157093/1000000)⟩⟩, .regular ⟨.polynomial 26,[368, 384, 390, 6, 28, 39, 334],⟨areaIndex (4,6,7),true,(145373/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[335, 61, 320],⟨areaIndex (0,3,9),false,(356479/500000)⟩⟩, .regular ⟨.polynomial 74,[395, 17, 363],⟨areaIndex (0,2,5),true,(329381/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[396, 387, 9],⟨areaIndex (0,2,7),true,(41029/125000)⟩⟩, .regular ⟨.polynomial 31,[397, 387, 9],⟨areaIndex (0,2,9),true,(93831/250000)⟩⟩,
   .regular ⟨.polynomial 80,[22, 390, 357],⟨areaIndex (0,3,5),true,(90123/250000)⟩⟩, .regular ⟨.polynomial 32,[10, 388, 40],⟨areaIndex (0,3,9),true,(230399/500000)⟩⟩,
   .regular ⟨.polynomial 75,[44, 389, 10],⟨areaIndex (0,4,9),true,(267633/500000)⟩⟩, .regular ⟨.polynomial 36,[18, 15, 371],⟨areaIndex (1,2,4),true,(103703/250000)⟩⟩,
   .regular ⟨.polynomial 76,[16, 18, 12],⟨areaIndex (1,4,9),true,(81719/200000)⟩⟩, .regular ⟨.polynomial 38,[23, 369, 41],⟨areaIndex (2,3,8),true,(46677/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(46677/125000)⟩, ⟨areaIndex (1,4,9),true,(81719/200000)⟩, ⟨areaIndex (1,2,4),true,(103703/250000)⟩,
   ⟨areaIndex (0,4,9),true,(267633/500000)⟩, ⟨areaIndex (0,3,9),true,(230399/500000)⟩, ⟨areaIndex (0,3,5),true,(90123/250000)⟩,
   ⟨areaIndex (0,2,9),true,(93831/250000)⟩, ⟨areaIndex (0,2,7),true,(41029/125000)⟩, ⟨areaIndex (0,2,5),true,(329381/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(356479/500000)⟩, ⟨areaIndex (4,6,7),true,(145373/1000000)⟩, ⟨areaIndex (2,5,8),true,(157093/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,7), 6,3,4, false⟩,[51, 380, 395, 409, 401, 389, 254],⟨areaIndex (3,4,6),true,(65089/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,4,5, false⟩,[52, 381, 396, 410, 321, 386, 30],⟨areaIndex (4,5,6),true,(415323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,5,8, true⟩,[53, 382, 397, 411, 398, 14, 357],⟨areaIndex (5,6,8),true,(31507/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[347, 377, 51, 10, 348, 404],⟨areaIndex (0,3,7),false,(383081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,4, false⟩,[348, 378, 52, 11, 348],⟨areaIndex (0,4,7),false,(92069/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[349, 379, 53, 12, 45, 384],⟨areaIndex (2,3,7),true,(1501/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, true⟩,[350, 380, 54, 13, 346, 335],⟨areaIndex (4,5,7),false,(271099/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,3, true⟩,[350, 23, 401, 411, 47, 11],⟨areaIndex (0,3,6),true,(110151/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,4, true⟩,[351, 24, 402, 412, 47, 11],⟨areaIndex (0,4,6),true,(238617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[352, 25, 403, 413, 17, 44],⟨areaIndex (0,5,6),true,(143571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[353, 26, 404, 414, 354, 33],⟨areaIndex (2,4,6),false,(52769/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,3,9, false⟩,[354, 27, 405, 415, 20, 341],⟨areaIndex (3,6,9),false,(245961/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,6,9),false,(245961/500000)⟩, ⟨areaIndex (2,4,6),false,(52769/100000)⟩, ⟨areaIndex (0,5,6),true,(143571/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(238617/1000000)⟩, ⟨areaIndex (0,3,6),true,(110151/500000)⟩, ⟨areaIndex (4,5,7),false,(271099/500000)⟩,
   ⟨areaIndex (2,3,7),true,(1501/12500)⟩, ⟨areaIndex (0,4,7),false,(92069/200000)⟩, ⟨areaIndex (0,3,7),false,(383081/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(31507/250000)⟩, ⟨areaIndex (4,5,6),true,(415323/1000000)⟩, ⟨areaIndex (3,4,6),true,(65089/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 6,4,8, false⟩,[355, 28, 406, 416, 411, 45, 25],⟨areaIndex (4,6,8),true,(40677/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[62, 364, 406, 56, 360, 359],⟨areaIndex (0,1,7),false,(187539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[348, 12, 397, 398, 401, 268, 46],⟨areaIndex (3,6,7),true,(6033/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[290, 378, 26, 15, 21, 24, 354],⟨areaIndex (0,8,9),false,(180613/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,4, true⟩,[280, 1, 33, 10, 55, 417, 7],⟨areaIndex (0,4,7),true,(15683/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[281, 2, 34, 11, 50, 382, 4],⟨areaIndex (4,7,8),true,(171429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[347, 376, 29, 51, 394, 382, 49],⟨areaIndex (3,8,9),true,(54151/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[8, 29, 36, 393, 395, 383, 49],⟨areaIndex (3,7,9),true,(6931/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,5, true⟩,[8, 372, 0, 5, 25, 10, 55],⟨areaIndex (0,5,7),true,(257377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[9, 373, 1, 6, 49, 46, 55],⟨areaIndex (0,7,8),true,(41239/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[340, 19, 9, 380, 276, 54, 7],⟨areaIndex (3,7,8),true,(40367/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[16, 378, 5, 381, 62, 31, 30],⟨areaIndex (0,2,8),true,(399917/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(399917/1000000)⟩, ⟨areaIndex (3,7,8),true,(40367/250000)⟩, ⟨areaIndex (0,7,8),true,(41239/200000)⟩,
   ⟨areaIndex (0,5,7),true,(257377/1000000)⟩, ⟨areaIndex (3,7,9),true,(6931/50000)⟩, ⟨areaIndex (3,8,9),true,(54151/250000)⟩,
   ⟨areaIndex (4,7,8),true,(171429/1000000)⟩, ⟨areaIndex (0,4,7),true,(15683/50000)⟩, ⟨areaIndex (0,8,9),false,(180613/250000)⟩,
   ⟨areaIndex (3,6,7),true,(6033/50000)⟩, ⟨areaIndex (0,1,7),false,(187539/500000)⟩, ⟨areaIndex (4,6,8),true,(40677/250000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 49,[419, 9],⟨areaIndex (0,2,3),true,(72051/100000)⟩⟩, .regular ⟨.polynomial 50,[420, 35],⟨areaIndex (0,2,4),true,(745223/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[435, 18, 45],⟨areaIndex (0,1,3),true,(420213/1000000)⟩⟩, .regular ⟨.polynomial 81,[431, 17, 399],⟨areaIndex (0,2,5),true,(329571/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[43, 421, 8],⟨areaIndex (0,3,9),true,(115259/250000)⟩⟩, .regular ⟨.polynomial 4,[8, 422, 383],⟨areaIndex (0,5,9),true,(443377/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[8, 423, 381],⟨areaIndex (0,8,9),true,(78439/200000)⟩⟩, .regular ⟨.polynomial 55,[405, 401, 13],⟨areaIndex (2,4,8),true,(357429/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[395, 9, 387],⟨areaIndex (3,5,7),true,(86867/250000)⟩⟩, .regular ⟨.polynomial 57,[396, 14, 386],⟨areaIndex (3,5,9),true,(100651/250000)⟩⟩,
   .regular ⟨.polynomial 58,[19, 14, 386],⟨areaIndex (3,6,9),true,(8807/25000)⟩⟩, .regular ⟨.polynomial 59,[393, 17, 390],⟨areaIndex (4,5,7),true,(357429/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(357429/1000000)⟩, ⟨areaIndex (3,6,9),true,(8807/25000)⟩, ⟨areaIndex (3,5,9),true,(100651/250000)⟩,
   ⟨areaIndex (3,5,7),true,(86867/250000)⟩, ⟨areaIndex (2,4,8),true,(357429/1000000)⟩, ⟨areaIndex (0,8,9),true,(78439/200000)⟩,
   ⟨areaIndex (0,5,9),true,(443377/1000000)⟩, ⟨areaIndex (0,3,9),true,(115259/250000)⟩, ⟨areaIndex (0,2,5),true,(329571/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(420213/1000000)⟩, ⟨areaIndex (0,2,4),true,(745223/1000000)⟩, ⟨areaIndex (0,2,3),true,(72051/100000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 60,[11, 435, 12, 437, 380],⟨areaIndex (0,3,8),true,(18319/125000)⟩⟩, .regular ⟨.polynomial 61,[12, 431, 441, 8, 380],⟨areaIndex (0,3,6),true,(110191/500000)⟩⟩,
   .regular ⟨.polynomial 78,[10, 432, 442, 8, 381],⟨areaIndex (0,5,6),true,(14417/100000)⟩⟩, .regular ⟨.polynomial 62,[443, 8, 15, 433, 382],⟨areaIndex (0,6,8),true,(4617/31250)⟩⟩,
   .regular ⟨.polynomial 10,[15, 414, 47, 419, 384],⟨areaIndex (2,3,7),true,(1201/10000)⟩⟩, .regular ⟨.polynomial 11,[15, 417, 47, 420, 386],⟨areaIndex (2,4,9),true,(134699/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[14, 418, 48, 420, 387],⟨areaIndex (2,5,9),true,(363529/1000000)⟩⟩, .regular ⟨.polynomial 84,[451, 417, 50, 61, 38],⟨areaIndex (1,2,7),true,(167679/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[452, 24, 437, 431, 40],⟨areaIndex (1,7,9),true,(24707/200000)⟩⟩, .regular ⟨.polynomial 68,[434, 449, 44, 456, 429, 20, 389],⟨areaIndex (1,3,6),true,(21387/200000)⟩⟩,
   .regular ⟨.polynomial 15,[435, 53, 300, 457, 433, 20, 391],⟨areaIndex (1,4,7),true,(78303/500000)⟩⟩, .regular ⟨.polynomial 17,[451, 0, 442, 49, 54, 431, 396],⟨areaIndex (2,6,7),true,(143241/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(143241/1000000)⟩, ⟨areaIndex (1,4,7),true,(78303/500000)⟩, ⟨areaIndex (1,3,6),true,(21387/200000)⟩,
   ⟨areaIndex (1,7,9),true,(24707/200000)⟩, ⟨areaIndex (1,2,7),true,(167679/1000000)⟩, ⟨areaIndex (2,5,9),true,(363529/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(134699/1000000)⟩, ⟨areaIndex (2,3,7),true,(1201/10000)⟩, ⟨areaIndex (0,6,8),true,(4617/31250)⟩,
   ⟨areaIndex (0,5,6),true,(14417/100000)⟩, ⟨areaIndex (0,3,6),true,(110191/500000)⟩, ⟨areaIndex (0,3,8),true,(18319/125000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 18,[452, 49, 442, 50, 54, 432, 397],⟨areaIndex (2,6,9),true,(9543/50000)⟩⟩, .regular ⟨.polynomial 70,[11, 423, 34, 23, 444, 428, 38],⟨areaIndex (0,3,7),true,(230111/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[426, 33, 21, 424, 56, 304, 395],⟨areaIndex (4,7,9),true,(65239/500000)⟩⟩, .regular ⟨.polynomial 83,[17, 19, 8, 416, 427, 409, 326],⟨areaIndex (4,8,9),true,(51367/250000)⟩⟩,
   .regular ⟨.polynomial 79,[25, 407, 439, 448, 460, 415, 48],⟨areaIndex (1,5,8),true,(199201/1000000)⟩⟩, .regular ⟨.polynomial 22,[28, 406, 429, 449, 59, 416, 62],⟨areaIndex (2,5,8),true,(158769/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[433, 449, 455, 6, 28, 39, 399],⟨areaIndex (4,6,7),true,(72947/500000)⟩⟩, .regular ⟨.polynomial 73,[400, 61, 385],⟨areaIndex (0,3,9),false,(710033/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[460, 17, 428],⟨areaIndex (0,2,5),true,(33017/100000)⟩⟩, .regular ⟨.polynomial 30,[461, 452, 9],⟨areaIndex (0,2,7),true,(329241/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[462, 452, 9],⟨areaIndex (0,2,9),true,(18843/50000)⟩⟩, .regular ⟨.polynomial 80,[22, 455, 422],⟨areaIndex (0,3,5),true,(360877/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(360877/1000000)⟩, ⟨areaIndex (0,2,9),true,(18843/50000)⟩, ⟨areaIndex (0,2,7),true,(329241/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(33017/100000)⟩, ⟨areaIndex (0,3,9),false,(710033/1000000)⟩, ⟨areaIndex (4,6,7),true,(72947/500000)⟩,
   ⟨areaIndex (2,5,8),true,(158769/1000000)⟩, ⟨areaIndex (1,5,8),true,(199201/1000000)⟩, ⟨areaIndex (4,8,9),true,(51367/250000)⟩,
   ⟨areaIndex (4,7,9),true,(65239/500000)⟩, ⟨areaIndex (0,3,7),true,(230111/1000000)⟩, ⟨areaIndex (2,6,9),true,(9543/50000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 32,[10, 453, 40],⟨areaIndex (0,3,9),true,(461731/1000000)⟩⟩, .regular ⟨.polynomial 75,[44, 454, 10],⟨areaIndex (0,4,9),true,(268569/500000)⟩⟩,
   .regular ⟨.polynomial 36,[18, 15, 436],⟨areaIndex (1,2,4),true,(83457/200000)⟩⟩, .regular ⟨.polynomial 76,[16, 18, 12],⟨areaIndex (1,4,9),true,(410619/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[23, 434, 41],⟨areaIndex (2,3,8),true,(46821/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,3,4, false⟩,[51, 445, 460, 474, 466, 454, 319],⟨areaIndex (3,4,6),true,(130197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,4,5, false⟩,[52, 446, 461, 475, 386, 451, 30],⟨areaIndex (4,5,6),true,(415623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,5,8, true⟩,[53, 447, 462, 476, 463, 14, 422],⟨areaIndex (5,6,8),true,(25271/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[412, 442, 51, 10, 413, 469],⟨areaIndex (0,3,7),false,(381937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,4, false⟩,[413, 443, 52, 11, 413],⟨areaIndex (0,4,7),false,(57417/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[414, 444, 53, 12, 45, 449],⟨areaIndex (2,3,7),true,(24047/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, true⟩,[415, 445, 54, 13, 411, 400],⟨areaIndex (4,5,7),false,(541189/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(541189/1000000)⟩, ⟨areaIndex (2,3,7),true,(24047/200000)⟩, ⟨areaIndex (0,4,7),false,(57417/125000)⟩,
   ⟨areaIndex (0,3,7),false,(381937/1000000)⟩, ⟨areaIndex (5,6,8),true,(25271/200000)⟩, ⟨areaIndex (4,5,6),true,(415623/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(130197/1000000)⟩, ⟨areaIndex (2,3,8),true,(46821/125000)⟩, ⟨areaIndex (1,4,9),true,(410619/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(83457/200000)⟩, ⟨areaIndex (0,4,9),true,(268569/500000)⟩, ⟨areaIndex (0,3,9),true,(461731/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 6,0,3, true⟩,[415, 23, 466, 476, 47, 11],⟨areaIndex (0,3,6),true,(220511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,4, true⟩,[416, 24, 467, 477, 47, 11],⟨areaIndex (0,4,6),true,(119593/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[417, 25, 468, 478, 17, 44],⟨areaIndex (0,5,6),true,(72141/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[418, 26, 469, 479, 419, 33],⟨areaIndex (2,4,6),false,(52759/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,3,9, false⟩,[419, 27, 470, 480, 20, 406],⟨areaIndex (3,6,9),false,(490089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,4,8, false⟩,[420, 28, 471, 481, 476, 45, 25],⟨areaIndex (4,6,8),true,(81649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[62, 429, 471, 56, 425, 424],⟨areaIndex (0,1,7),false,(23433/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[413, 12, 462, 463, 466, 333, 46],⟨areaIndex (3,6,7),true,(60377/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[355, 443, 26, 15, 21, 24, 419],⟨areaIndex (0,8,9),false,(360737/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,4, true⟩,[345, 1, 33, 10, 55, 482, 7],⟨areaIndex (0,4,7),true,(78551/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[346, 2, 34, 11, 50, 447, 4],⟨areaIndex (4,7,8),true,(34371/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[412, 441, 29, 51, 459, 447, 49],⟨areaIndex (3,8,9),true,(109263/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(109263/500000)⟩, ⟨areaIndex (4,7,8),true,(34371/200000)⟩, ⟨areaIndex (0,4,7),true,(78551/250000)⟩,
   ⟨areaIndex (0,8,9),false,(360737/500000)⟩, ⟨areaIndex (3,6,7),true,(60377/500000)⟩, ⟨areaIndex (0,1,7),false,(23433/62500)⟩,
   ⟨areaIndex (4,6,8),true,(81649/500000)⟩, ⟨areaIndex (3,6,9),false,(490089/1000000)⟩, ⟨areaIndex (2,4,6),false,(52759/100000)⟩,
   ⟨areaIndex (0,5,6),true,(72141/500000)⟩, ⟨areaIndex (0,4,6),true,(119593/500000)⟩, ⟨areaIndex (0,3,6),true,(220511/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[8, 29, 36, 458, 460, 448, 49],⟨areaIndex (3,7,9),true,(8669/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,5, true⟩,[8, 437, 0, 5, 25, 10, 55],⟨areaIndex (0,5,7),true,(259077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[9, 438, 1, 6, 49, 46, 55],⟨areaIndex (0,7,8),true,(207413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[405, 19, 9, 445, 341, 54, 7],⟨areaIndex (3,7,8),true,(20237/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[16, 443, 5, 446, 62, 31, 30],⟨areaIndex (0,2,8),true,(401019/1000000)⟩⟩, .regular ⟨.polynomial 49,[484, 9],⟨areaIndex (0,2,3),true,(180151/250000)⟩⟩,
   .regular ⟨.polynomial 50,[485, 35],⟨areaIndex (0,2,4),true,(46609/62500)⟩⟩, .regular ⟨.polynomial 77,[500, 18, 45],⟨areaIndex (0,1,3),true,(210223/500000)⟩⟩,
   .regular ⟨.polynomial 81,[496, 17, 464],⟨areaIndex (0,2,5),true,(165141/500000)⟩⟩, .regular ⟨.polynomial 51,[43, 486, 8],⟨areaIndex (0,3,9),true,(92363/200000)⟩⟩,
   .regular ⟨.polynomial 4,[8, 487, 448],⟨areaIndex (0,5,9),true,(445077/1000000)⟩⟩, .regular ⟨.polynomial 52,[8, 488, 446],⟨areaIndex (0,8,9),true,(393413/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(393413/1000000)⟩, ⟨areaIndex (0,5,9),true,(445077/1000000)⟩, ⟨areaIndex (0,3,9),true,(92363/200000)⟩,
   ⟨areaIndex (0,2,5),true,(165141/500000)⟩, ⟨areaIndex (0,1,3),true,(210223/500000)⟩, ⟨areaIndex (0,2,4),true,(46609/62500)⟩,
   ⟨areaIndex (0,2,3),true,(180151/250000)⟩, ⟨areaIndex (0,2,8),true,(401019/1000000)⟩, ⟨areaIndex (3,7,8),true,(20237/125000)⟩,
   ⟨areaIndex (0,7,8),true,(207413/1000000)⟩, ⟨areaIndex (0,5,7),true,(259077/1000000)⟩, ⟨areaIndex (3,7,9),true,(8669/62500)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 55,[470, 466, 13],⟨areaIndex (2,4,8),true,(71571/200000)⟩⟩, .regular ⟨.polynomial 56,[460, 9, 452],⟨areaIndex (3,5,7),true,(43487/125000)⟩⟩,
   .regular ⟨.polynomial 57,[461, 14, 451],⟨areaIndex (3,5,9),true,(202263/500000)⟩⟩, .regular ⟨.polynomial 58,[19, 14, 451],⟨areaIndex (3,6,9),true,(176229/500000)⟩⟩,
   .regular ⟨.polynomial 59,[458, 17, 455],⟨areaIndex (4,5,7),true,(71571/200000)⟩⟩, .regular ⟨.polynomial 60,[11, 500, 12, 502, 445],⟨areaIndex (0,3,8),true,(146757/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[12, 496, 506, 8, 445],⟨areaIndex (0,3,6),true,(3446/15625)⟩⟩, .regular ⟨.polynomial 78,[10, 497, 507, 8, 446],⟨areaIndex (0,5,6),true,(7231/50000)⟩⟩,
   .regular ⟨.polynomial 62,[508, 8, 15, 498, 447],⟨areaIndex (0,6,8),true,(148177/1000000)⟩⟩, .regular ⟨.polynomial 10,[15, 479, 47, 484, 449],⟨areaIndex (2,3,7),true,(24049/200000)⟩⟩,
   .regular ⟨.polynomial 11,[15, 482, 47, 485, 451],⟨areaIndex (2,4,9),true,(33743/250000)⟩⟩, .regular ⟨.polynomial 82,[14, 483, 48, 485, 452],⟨areaIndex (2,5,9),true,(182473/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(182473/500000)⟩, ⟨areaIndex (2,4,9),true,(33743/250000)⟩, ⟨areaIndex (2,3,7),true,(24049/200000)⟩,
   ⟨areaIndex (0,6,8),true,(148177/1000000)⟩, ⟨areaIndex (0,5,6),true,(7231/50000)⟩, ⟨areaIndex (0,3,6),true,(3446/15625)⟩,
   ⟨areaIndex (0,3,8),true,(146757/1000000)⟩, ⟨areaIndex (4,5,7),true,(71571/200000)⟩, ⟨areaIndex (3,6,9),true,(176229/500000)⟩,
   ⟨areaIndex (3,5,9),true,(202263/500000)⟩, ⟨areaIndex (3,5,7),true,(43487/125000)⟩, ⟨areaIndex (2,4,8),true,(71571/200000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 84,[516, 482, 50, 61, 38],⟨areaIndex (1,2,7),true,(168739/1000000)⟩⟩, .regular ⟨.polynomial 85,[517, 24, 502, 496, 40],⟨areaIndex (1,7,9),true,(61983/500000)⟩⟩,
   .regular ⟨.polynomial 68,[499, 514, 44, 521, 494, 20, 454],⟨areaIndex (1,3,6),true,(106947/1000000)⟩⟩, .regular ⟨.polynomial 15,[500, 53, 365, 522, 498, 20, 456],⟨areaIndex (1,4,7),true,(78429/500000)⟩⟩,
   .regular ⟨.polynomial 17,[516, 0, 507, 49, 54, 496, 461],⟨areaIndex (2,6,7),true,(28767/200000)⟩⟩, .regular ⟨.polynomial 18,[517, 49, 507, 50, 54, 497, 462],⟨areaIndex (2,6,9),true,(191821/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[11, 488, 34, 23, 509, 493, 38],⟨areaIndex (0,3,7),true,(46087/200000)⟩⟩, .regular ⟨.polynomial 71,[491, 33, 21, 489, 56, 369, 460],⟨areaIndex (4,7,9),true,(16351/125000)⟩⟩,
   .regular ⟨.polynomial 83,[17, 19, 8, 481, 492, 474, 391],⟨areaIndex (4,8,9),true,(1291/6250)⟩⟩, .regular ⟨.polynomial 79,[25, 472, 504, 513, 525, 480, 48],⟨areaIndex (1,5,8),true,(99927/500000)⟩⟩,
   .regular ⟨.polynomial 22,[28, 471, 494, 514, 59, 481, 62],⟨areaIndex (2,5,8),true,(39909/250000)⟩⟩, .regular ⟨.polynomial 26,[498, 514, 520, 6, 28, 39, 464],⟨areaIndex (4,6,7),true,(146161/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(146161/1000000)⟩, ⟨areaIndex (2,5,8),true,(39909/250000)⟩, ⟨areaIndex (1,5,8),true,(99927/500000)⟩,
   ⟨areaIndex (4,8,9),true,(1291/6250)⟩, ⟨areaIndex (4,7,9),true,(16351/125000)⟩, ⟨areaIndex (0,3,7),true,(46087/200000)⟩,
   ⟨areaIndex (2,6,9),true,(191821/1000000)⟩, ⟨areaIndex (2,6,7),true,(28767/200000)⟩, ⟨areaIndex (1,4,7),true,(78429/500000)⟩,
   ⟨areaIndex (1,3,6),true,(106947/1000000)⟩, ⟨areaIndex (1,7,9),true,(61983/500000)⟩, ⟨areaIndex (1,2,7),true,(168739/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 73,[465, 61, 450],⟨areaIndex (0,3,9),false,(708497/1000000)⟩⟩, .regular ⟨.polynomial 74,[525, 17, 493],⟨areaIndex (0,2,5),true,(16531/50000)⟩⟩,
   .regular ⟨.polynomial 30,[526, 517, 9],⟨areaIndex (0,2,7),true,(65967/200000)⟩⟩, .regular ⟨.polynomial 31,[527, 517, 9],⟨areaIndex (0,2,9),true,(377821/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[22, 520, 487],⟨areaIndex (0,3,5),true,(180541/500000)⟩⟩, .regular ⟨.polynomial 32,[10, 518, 40],⟨areaIndex (0,3,9),true,(462139/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[44, 519, 10],⟨areaIndex (0,4,9),true,(134503/250000)⟩⟩, .regular ⟨.polynomial 36,[18, 15, 501],⟨areaIndex (1,2,4),true,(418597/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[16, 18, 12],⟨areaIndex (1,4,9),true,(25727/62500)⟩⟩, .regular ⟨.polynomial 38,[23, 499, 41],⟨areaIndex (2,3,8),true,(375141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,4,5, false⟩,[51, 510, 525, 539, 450, 515, 29],⟨areaIndex (4,5,6),true,(103943/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,5,8, true⟩,[52, 511, 526, 540, 527, 13, 486],⟨areaIndex (5,6,8),true,(126531/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(126531/1000000)⟩, ⟨areaIndex (4,5,6),true,(103943/250000)⟩, ⟨areaIndex (2,3,8),true,(375141/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(25727/62500)⟩, ⟨areaIndex (1,2,4),true,(418597/1000000)⟩, ⟨areaIndex (0,4,9),true,(134503/250000)⟩,
   ⟨areaIndex (0,3,9),true,(462139/1000000)⟩, ⟨areaIndex (0,3,5),true,(180541/500000)⟩, ⟨areaIndex (0,2,9),true,(377821/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(65967/200000)⟩, ⟨areaIndex (0,2,5),true,(16531/50000)⟩, ⟨areaIndex (0,3,9),false,(708497/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[476, 506, 50, 9, 477, 533],⟨areaIndex (0,3,7),false,(381263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,4, false⟩,[477, 507, 51, 10, 477],⟨areaIndex (0,4,7),false,(229371/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[478, 508, 52, 11, 44, 513],⟨areaIndex (2,3,7),true,(4813/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, true⟩,[479, 509, 53, 12, 475, 464],⟨areaIndex (4,5,7),false,(108119/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,3, true⟩,[479, 22, 530, 540, 46, 10],⟨areaIndex (0,3,6),true,(44121/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,4, true⟩,[480, 23, 531, 541, 46, 10],⟨areaIndex (0,4,6),true,(119723/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[481, 24, 532, 542, 16, 43],⟨areaIndex (0,5,6),true,(144683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[482, 25, 533, 543, 483, 32],⟨areaIndex (2,4,6),false,(527539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,3,9, false⟩,[483, 26, 534, 544, 19, 470],⟨areaIndex (3,6,9),false,(244563/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,4,8, false⟩,[484, 27, 535, 545, 540, 44, 24],⟨areaIndex (4,6,8),true,(81791/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[61, 493, 535, 55, 489, 488],⟨areaIndex (0,1,7),false,(374849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[477, 12, 526, 527, 530, 397, 45],⟨areaIndex (3,6,7),true,(120799/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,6,7),true,(120799/1000000)⟩, ⟨areaIndex (0,1,7),false,(374849/1000000)⟩, ⟨areaIndex (4,6,8),true,(81791/500000)⟩,
   ⟨areaIndex (3,6,9),false,(244563/500000)⟩, ⟨areaIndex (2,4,6),false,(527539/1000000)⟩, ⟨areaIndex (0,5,6),true,(144683/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(119723/500000)⟩, ⟨areaIndex (0,3,6),true,(44121/200000)⟩, ⟨areaIndex (4,5,7),false,(108119/200000)⟩,
   ⟨areaIndex (2,3,7),true,(4813/40000)⟩, ⟨areaIndex (0,4,7),false,(229371/500000)⟩, ⟨areaIndex (0,3,7),false,(381263/1000000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[419, 507, 25, 14, 20, 23, 483],⟨areaIndex (0,8,9),false,(360471/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,4, true⟩,[409, 1, 32, 10, 54, 546, 7],⟨areaIndex (0,4,7),true,(62891/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[410, 2, 33, 11, 49, 511, 4],⟨areaIndex (4,7,8),true,(86029/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[476, 505, 28, 50, 523, 511, 48],⟨areaIndex (3,8,9),true,(3429/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[8, 28, 35, 522, 524, 512, 48],⟨areaIndex (3,7,9),true,(138739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,5, true⟩,[8, 501, 0, 5, 24, 10, 54],⟨areaIndex (0,5,7),true,(16251/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[9, 502, 1, 6, 48, 45, 54],⟨areaIndex (0,7,8),true,(52019/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[469, 19, 9, 509, 405, 53, 7],⟨areaIndex (3,7,8),true,(162103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[16, 507, 5, 510, 61, 30, 29],⟨areaIndex (0,2,8),true,(200817/500000)⟩⟩, .regular ⟨.polynomial 49,[548, 9],⟨areaIndex (0,2,3),true,(720649/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[549, 34],⟨areaIndex (0,2,4),true,(746011/1000000)⟩⟩, .regular ⟨.polynomial 77,[564, 18, 44],⟨areaIndex (0,1,3),true,(52569/125000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(52569/125000)⟩, ⟨areaIndex (0,2,4),true,(746011/1000000)⟩, ⟨areaIndex (0,2,3),true,(720649/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(200817/500000)⟩, ⟨areaIndex (3,7,8),true,(162103/1000000)⟩, ⟨areaIndex (0,7,8),true,(52019/250000)⟩,
   ⟨areaIndex (0,5,7),true,(16251/62500)⟩, ⟨areaIndex (3,7,9),true,(138739/1000000)⟩, ⟨areaIndex (3,8,9),true,(3429/15625)⟩,
   ⟨areaIndex (4,7,8),true,(86029/500000)⟩, ⟨areaIndex (0,4,7),true,(62891/200000)⟩, ⟨areaIndex (0,8,9),false,(360471/500000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 81,[560, 17, 528],⟨areaIndex (0,2,5),true,(330683/1000000)⟩⟩, .regular ⟨.polynomial 51,[42, 550, 8],⟨areaIndex (0,3,9),true,(231087/500000)⟩⟩,
   .regular ⟨.polynomial 4,[8, 551, 512],⟨areaIndex (0,5,9),true,(6969/15625)⟩⟩, .regular ⟨.polynomial 52,[8, 552, 510],⟨areaIndex (0,8,9),true,(98519/250000)⟩⟩,
   .regular ⟨.polynomial 55,[534, 530, 13],⟨areaIndex (2,4,8),true,(179029/500000)⟩⟩, .regular ⟨.polynomial 56,[524, 9, 516],⟨areaIndex (3,5,7),true,(348103/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[525, 14, 515],⟨areaIndex (3,5,9),true,(25341/62500)⟩⟩, .regular ⟨.polynomial 58,[19, 14, 515],⟨areaIndex (3,6,9),true,(176269/500000)⟩⟩,
   .regular ⟨.polynomial 59,[522, 17, 519],⟨areaIndex (4,5,7),true,(179029/500000)⟩⟩, .regular ⟨.polynomial 60,[11, 564, 12, 566, 509],⟨areaIndex (0,3,8),true,(14687/100000)⟩⟩,
   .regular ⟨.polynomial 61,[12, 560, 570, 8, 509],⟨areaIndex (0,3,6),true,(11031/50000)⟩⟩, .regular ⟨.polynomial 78,[10, 561, 571, 8, 510],⟨areaIndex (0,5,6),true,(144869/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(144869/1000000)⟩, ⟨areaIndex (0,3,6),true,(11031/50000)⟩, ⟨areaIndex (0,3,8),true,(14687/100000)⟩,
   ⟨areaIndex (4,5,7),true,(179029/500000)⟩, ⟨areaIndex (3,6,9),true,(176269/500000)⟩, ⟨areaIndex (3,5,9),true,(25341/62500)⟩,
   ⟨areaIndex (3,5,7),true,(348103/1000000)⟩, ⟨areaIndex (2,4,8),true,(179029/500000)⟩, ⟨areaIndex (0,8,9),true,(98519/250000)⟩,
   ⟨areaIndex (0,5,9),true,(6969/15625)⟩, ⟨areaIndex (0,3,9),true,(231087/500000)⟩, ⟨areaIndex (0,2,5),true,(330683/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 62,[572, 8, 15, 562, 511],⟨areaIndex (0,6,8),true,(29683/200000)⟩⟩, .regular ⟨.polynomial 10,[15, 543, 46, 548, 513],⟨areaIndex (2,3,7),true,(12033/100000)⟩⟩,
   .regular ⟨.polynomial 11,[15, 546, 46, 549, 515],⟨areaIndex (2,4,9),true,(4223/31250)⟩⟩, .regular ⟨.polynomial 82,[14, 547, 47, 549, 516],⟨areaIndex (2,5,9),true,(91457/250000)⟩⟩,
   .regular ⟨.polynomial 84,[580, 546, 49, 60, 38],⟨areaIndex (1,2,7),true,(169341/1000000)⟩⟩, .regular ⟨.polynomial 85,[581, 24, 566, 560, 40],⟨areaIndex (1,7,9),true,(124211/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[563, 51, 428, 585, 561, 19, 519],⟨areaIndex (1,4,7),true,(78501/500000)⟩⟩, .regular ⟨.polynomial 17,[579, 0, 570, 47, 52, 559, 524],⟨areaIndex (2,6,7),true,(72081/500000)⟩⟩,
   .regular ⟨.polynomial 18,[580, 47, 570, 48, 52, 560, 525],⟨areaIndex (2,6,9),true,(24043/125000)⟩⟩, .regular ⟨.polynomial 70,[10, 551, 33, 22, 572, 556, 37],⟨areaIndex (0,3,7),true,(46119/200000)⟩⟩,
   .regular ⟨.polynomial 71,[554, 32, 20, 552, 54, 432, 523],⟨areaIndex (4,7,9),true,(130991/1000000)⟩⟩, .regular ⟨.polynomial 83,[16, 18, 7, 544, 555, 537, 454],⟨areaIndex (4,8,9),true,(51777/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(51777/250000)⟩, ⟨areaIndex (4,7,9),true,(130991/1000000)⟩, ⟨areaIndex (0,3,7),true,(46119/200000)⟩,
   ⟨areaIndex (2,6,9),true,(24043/125000)⟩, ⟨areaIndex (2,6,7),true,(72081/500000)⟩, ⟨areaIndex (1,4,7),true,(78501/500000)⟩,
   ⟨areaIndex (1,7,9),true,(124211/1000000)⟩, ⟨areaIndex (1,2,7),true,(169341/1000000)⟩, ⟨areaIndex (2,5,9),true,(91457/250000)⟩,
   ⟨areaIndex (2,4,9),true,(4223/31250)⟩, ⟨areaIndex (2,3,7),true,(12033/100000)⟩, ⟨areaIndex (0,6,8),true,(29683/200000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 79,[24, 535, 567, 576, 588, 543, 47],⟨areaIndex (1,5,8),true,(200233/1000000)⟩⟩, .regular ⟨.polynomial 22,[27, 534, 557, 577, 57, 544, 60],⟨areaIndex (2,5,8),true,(32023/200000)⟩⟩,
   .regular ⟨.polynomial 26,[561, 577, 583, 6, 27, 38, 527],⟨areaIndex (4,6,7),true,(146299/1000000)⟩⟩, .regular ⟨.polynomial 73,[528, 59, 513],⟨areaIndex (0,3,9),false,(44221/62500)⟩⟩,
   .regular ⟨.polynomial 74,[588, 16, 556],⟨areaIndex (0,2,5),true,(330869/1000000)⟩⟩, .regular ⟨.polynomial 30,[589, 580, 9],⟨areaIndex (0,2,7),true,(165081/500000)⟩⟩,
   .regular ⟨.polynomial 31,[590, 580, 9],⟨areaIndex (0,2,9),true,(47293/125000)⟩⟩, .regular ⟨.polynomial 80,[21, 583, 550],⟨areaIndex (0,3,5),true,(72239/200000)⟩⟩,
   .regular ⟨.polynomial 75,[42, 581, 9],⟨areaIndex (0,4,9),true,(269223/500000)⟩⟩, .regular ⟨.polynomial 36,[16, 14, 563],⟨areaIndex (1,2,4),true,(419343/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[15, 16, 11],⟨areaIndex (1,4,9),true,(103051/250000)⟩⟩, .regular ⟨.polynomial 38,[21, 561, 39],⟨areaIndex (2,3,8),true,(375433/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(375433/1000000)⟩, ⟨areaIndex (1,4,9),true,(103051/250000)⟩, ⟨areaIndex (1,2,4),true,(419343/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(269223/500000)⟩, ⟨areaIndex (0,3,5),true,(72239/200000)⟩, ⟨areaIndex (0,2,9),true,(47293/125000)⟩,
   ⟨areaIndex (0,2,7),true,(165081/500000)⟩, ⟨areaIndex (0,2,5),true,(330869/1000000)⟩, ⟨areaIndex (0,3,9),false,(44221/62500)⟩,
   ⟨areaIndex (4,6,7),true,(146299/1000000)⟩, ⟨areaIndex (2,5,8),true,(32023/200000)⟩, ⟨areaIndex (1,5,8),true,(200233/1000000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,7), 6,4,5, false⟩,[49, 572, 587, 601, 512, 577, 27],⟨areaIndex (4,5,6),true,(83169/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,5,8, true⟩,[50, 573, 588, 602, 589, 12, 548],⟨areaIndex (5,6,8),true,(15829/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[538, 568, 48, 8, 539, 595],⟨areaIndex (0,3,7),false,(95223/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,4, false⟩,[539, 569, 49, 9, 539],⟨areaIndex (0,4,7),false,(91683/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[540, 570, 50, 10, 42, 575],⟨areaIndex (2,3,7),true,(60187/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, true⟩,[541, 571, 51, 11, 537, 526],⟨areaIndex (4,5,7),false,(135067/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,4, true⟩,[541, 21, 592, 602, 43, 9],⟨areaIndex (0,4,6),true,(239577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[542, 22, 593, 603, 14, 40],⟨areaIndex (0,5,6),true,(18113/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[543, 23, 594, 604, 544, 29],⟨areaIndex (2,4,6),false,(131877/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,3,9, false⟩,[544, 24, 595, 605, 17, 531],⟨areaIndex (3,6,9),false,(488523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,4,8, false⟩,[545, 25, 596, 606, 601, 41, 22],⟨areaIndex (4,6,8),true,(81861/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[58, 554, 596, 52, 550, 549],⟨areaIndex (0,1,7),false,(74961/200000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(74961/200000)⟩, ⟨areaIndex (4,6,8),true,(81861/500000)⟩, ⟨areaIndex (3,6,9),false,(488523/1000000)⟩,
   ⟨areaIndex (2,4,6),false,(131877/250000)⟩, ⟨areaIndex (0,5,6),true,(18113/125000)⟩, ⟨areaIndex (0,4,6),true,(239577/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(135067/250000)⟩, ⟨areaIndex (2,3,7),true,(60187/500000)⟩, ⟨areaIndex (0,4,7),false,(91683/200000)⟩,
   ⟨areaIndex (0,3,7),false,(95223/250000)⟩, ⟨areaIndex (5,6,8),true,(15829/125000)⟩, ⟨areaIndex (4,5,6),true,(83169/200000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[538, 11, 587, 588, 591, 458, 42],⟨areaIndex (3,6,7),true,(120821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[480, 568, 23, 13, 18, 21, 544],⟨areaIndex (0,8,9),false,(180157/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,4, true⟩,[470, 1, 30, 9, 51, 607, 7],⟨areaIndex (0,4,7),true,(157291/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[471, 2, 31, 10, 46, 572, 4],⟨areaIndex (4,7,8),true,(172157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[537, 566, 26, 47, 584, 572, 45],⟨areaIndex (3,8,9),true,(43981/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[8, 26, 33, 583, 585, 573, 45],⟨areaIndex (3,7,9),true,(34689/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,5, true⟩,[8, 562, 0, 5, 22, 10, 51],⟨areaIndex (0,5,7),true,(260549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[9, 563, 1, 6, 45, 42, 51],⟨areaIndex (0,7,8),true,(208447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[530, 18, 9, 570, 466, 50, 7],⟨areaIndex (3,7,8),true,(40551/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[15, 568, 5, 571, 58, 28, 27],⟨areaIndex (0,2,8),true,(40197/100000)⟩⟩,
   .regular ⟨.polynomial 49,[609, 9],⟨areaIndex (0,2,3),true,(720671/1000000)⟩⟩, .regular ⟨.polynomial 50,[610, 32],⟨areaIndex (0,2,4),true,(746149/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(746149/1000000)⟩, ⟨areaIndex (0,2,3),true,(720671/1000000)⟩, ⟨areaIndex (0,2,8),true,(40197/100000)⟩,
   ⟨areaIndex (3,7,8),true,(40551/250000)⟩, ⟨areaIndex (0,7,8),true,(208447/1000000)⟩, ⟨areaIndex (0,5,7),true,(260549/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(34689/250000)⟩, ⟨areaIndex (3,8,9),true,(43981/200000)⟩, ⟨areaIndex (4,7,8),true,(172157/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(157291/500000)⟩, ⟨areaIndex (0,8,9),false,(180157/250000)⟩, ⟨areaIndex (3,6,7),true,(120821/1000000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 81,[620, 16, 588],⟨areaIndex (0,2,5),true,(41363/125000)⟩⟩, .regular ⟨.polynomial 51,[39, 610, 7],⟨areaIndex (0,3,9),true,(462351/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 611, 572],⟨areaIndex (0,5,9),true,(446549/1000000)⟩⟩, .regular ⟨.polynomial 52,[7, 612, 570],⟨areaIndex (0,8,9),true,(394447/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[594, 590, 12],⟨areaIndex (2,4,8),true,(358157/1000000)⟩⟩, .regular ⟨.polynomial 56,[584, 8, 576],⟨areaIndex (3,5,7),true,(87051/250000)⟩⟩,
   .regular ⟨.polynomial 57,[585, 13, 575],⟨areaIndex (3,5,9),true,(81181/200000)⟩⟩, .regular ⟨.polynomial 58,[18, 13, 575],⟨areaIndex (3,6,9),true,(352577/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[582, 16, 579],⟨areaIndex (4,5,7),true,(358157/1000000)⟩⟩, .regular ⟨.polynomial 60,[10, 624, 11, 626, 569],⟨areaIndex (0,3,8),true,(146931/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[11, 620, 630, 8, 569],⟨areaIndex (0,3,6),true,(220657/1000000)⟩⟩, .regular ⟨.polynomial 78,[10, 621, 631, 8, 570],⟨areaIndex (0,5,6),true,(14501/100000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(14501/100000)⟩, ⟨areaIndex (0,3,6),true,(220657/1000000)⟩, ⟨areaIndex (0,3,8),true,(146931/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(358157/1000000)⟩, ⟨areaIndex (3,6,9),true,(352577/1000000)⟩, ⟨areaIndex (3,5,9),true,(81181/200000)⟩,
   ⟨areaIndex (3,5,7),true,(87051/250000)⟩, ⟨areaIndex (2,4,8),true,(358157/1000000)⟩, ⟨areaIndex (0,8,9),true,(394447/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(446549/1000000)⟩, ⟨areaIndex (0,3,9),true,(462351/1000000)⟩, ⟨areaIndex (0,2,5),true,(41363/125000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 62,[632, 8, 14, 622, 571],⟨areaIndex (0,6,8),true,(148547/1000000)⟩⟩, .regular ⟨.polynomial 11,[13, 605, 42, 608, 574],⟨areaIndex (2,4,9),true,(16903/125000)⟩⟩,
   .regular ⟨.polynomial 82,[13, 606, 43, 608, 575],⟨areaIndex (2,5,9),true,(366309/1000000)⟩⟩, .regular ⟨.polynomial 84,[639, 605, 45, 56, 35],⟨areaIndex (1,2,7),true,(84839/500000)⟩⟩,
   .regular ⟨.polynomial 85,[640, 22, 625, 619, 37],⟨areaIndex (1,7,9),true,(15543/125000)⟩⟩, .regular ⟨.polynomial 15,[622, 47, 487, 644, 620, 17, 578],⟨areaIndex (1,4,7),true,(157081/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[638, 0, 629, 44, 48, 618, 583],⟨areaIndex (2,6,7),true,(28869/200000)⟩⟩, .regular ⟨.polynomial 18,[639, 44, 629, 45, 48, 619, 584],⟨areaIndex (2,6,9),true,(192637/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[9, 610, 31, 20, 631, 615, 35],⟨areaIndex (0,3,7),true,(115339/500000)⟩⟩, .regular ⟨.polynomial 71,[613, 30, 19, 611, 50, 491, 582],⟨areaIndex (4,7,9),true,(8193/62500)⟩⟩,
   .regular ⟨.polynomial 83,[15, 17, 7, 603, 614, 596, 513],⟨areaIndex (4,8,9),true,(207379/1000000)⟩⟩, .regular ⟨.polynomial 26,[618, 634, 640, 4, 23, 34, 584],⟨areaIndex (4,6,7),true,(36593/250000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(36593/250000)⟩, ⟨areaIndex (4,8,9),true,(207379/1000000)⟩, ⟨areaIndex (4,7,9),true,(8193/62500)⟩,
   ⟨areaIndex (0,3,7),true,(115339/500000)⟩, ⟨areaIndex (2,6,9),true,(192637/1000000)⟩, ⟨areaIndex (2,6,7),true,(28869/200000)⟩,
   ⟨areaIndex (1,4,7),true,(157081/1000000)⟩, ⟨areaIndex (1,7,9),true,(15543/125000)⟩, ⟨areaIndex (1,2,7),true,(84839/500000)⟩,
   ⟨areaIndex (2,5,9),true,(366309/1000000)⟩, ⟨areaIndex (2,4,9),true,(16903/125000)⟩, ⟨areaIndex (0,6,8),true,(148547/1000000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 73,[585, 53, 570],⟨areaIndex (0,3,9),false,(707013/1000000)⟩⟩, .regular ⟨.polynomial 74,[645, 13, 613],⟨areaIndex (0,2,5),true,(33101/100000)⟩⟩,
   .regular ⟨.polynomial 30,[646, 637, 7],⟨areaIndex (0,2,7),true,(66069/200000)⟩⟩, .regular ⟨.polynomial 31,[647, 637, 7],⟨areaIndex (0,2,9),true,(378637/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[18, 640, 607],⟨areaIndex (0,3,5),true,(45157/125000)⟩⟩, .regular ⟨.polynomial 75,[38, 638, 7],⟨areaIndex (0,4,9),true,(53867/100000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 12, 620],⟨areaIndex (1,2,4),true,(419759/1000000)⟩⟩, .regular ⟨.polynomial 76,[13, 14, 9],⟨areaIndex (1,4,9),true,(412513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,3,4, false⟩,[44, 628, 643, 657, 649, 637, 502],⟨areaIndex (3,4,6),true,(65109/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,4,5, false⟩,[45, 629, 644, 658, 569, 634, 24],⟨areaIndex (4,5,6),true,(415883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[594, 624, 43, 7, 595, 651],⟨areaIndex (0,3,7),false,(76137/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,4, false⟩,[595, 625, 44, 8, 595],⟨areaIndex (0,4,7),false,(57279/125000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(57279/125000)⟩, ⟨areaIndex (0,3,7),false,(76137/200000)⟩, ⟨areaIndex (4,5,6),true,(415883/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(65109/500000)⟩, ⟨areaIndex (1,4,9),true,(412513/1000000)⟩, ⟨areaIndex (1,2,4),true,(419759/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(53867/100000)⟩, ⟨areaIndex (0,3,5),true,(45157/125000)⟩, ⟨areaIndex (0,2,9),true,(378637/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(66069/200000)⟩, ⟨areaIndex (0,2,5),true,(33101/100000)⟩, ⟨areaIndex (0,3,9),false,(707013/1000000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[596, 626, 45, 9, 37, 631],⟨areaIndex (2,3,7),true,(120401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,4, true⟩,[596, 17, 647, 657, 37, 7],⟨areaIndex (0,4,6),true,(59911/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[597, 18, 648, 658, 12, 35],⟨areaIndex (0,5,6),true,(14503/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[598, 19, 649, 659, 599, 25],⟨areaIndex (2,4,6),false,(131873/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,3,9, false⟩,[599, 20, 650, 660, 15, 586],⟨areaIndex (3,6,9),false,(97639/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,4,8, false⟩,[600, 21, 651, 661, 656, 36, 18],⟨areaIndex (4,6,8),true,(163791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[52, 609, 651, 46, 605, 604],⟨areaIndex (0,1,7),false,(374779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[593, 9, 642, 643, 646, 513, 37],⟨areaIndex (3,6,7),true,(120831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,4, true⟩,[524, 0, 25, 7, 44, 661, 6],⟨areaIndex (0,4,7),true,(157323/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[525, 1, 26, 8, 40, 626, 3],⟨areaIndex (4,7,8),true,(34441/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[6, 22, 27, 636, 638, 626, 38],⟨areaIndex (3,7,9),true,(34691/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,5, true⟩,[6, 615, 0, 3, 18, 8, 44],⟨areaIndex (0,5,7),true,(16303/62500)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(16303/62500)⟩, ⟨areaIndex (3,7,9),true,(34691/250000)⟩, ⟨areaIndex (4,7,8),true,(34441/200000)⟩,
   ⟨areaIndex (0,4,7),true,(157323/500000)⟩, ⟨areaIndex (3,6,7),true,(120831/1000000)⟩, ⟨areaIndex (0,1,7),false,(374779/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(163791/1000000)⟩, ⟨areaIndex (3,6,9),false,(97639/200000)⟩, ⟨areaIndex (2,4,6),false,(131873/250000)⟩,
   ⟨areaIndex (0,5,6),true,(14503/100000)⟩, ⟨areaIndex (0,4,6),true,(59911/250000)⟩, ⟨areaIndex (2,3,7),true,(120401/1000000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[7, 616, 1, 4, 38, 35, 44],⟨areaIndex (0,7,8),true,(208651/1000000)⟩⟩, .regular ⟨.polynomial 49,[660, 5],⟨areaIndex (0,2,3),true,(720681/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[661, 26],⟨areaIndex (0,2,4),true,(373111/500000)⟩⟩, .regular ⟨.polynomial 0,[676, 13, 651],⟨areaIndex (0,1,4),true,(106411/250000)⟩⟩,
   .regular ⟨.polynomial 81,[672, 13, 640],⟨areaIndex (0,2,5),true,(33103/100000)⟩⟩, .regular ⟨.polynomial 51,[32, 662, 6],⟨areaIndex (0,3,9),true,(231221/500000)⟩⟩,
   .regular ⟨.polynomial 86,[9, 663, 32],⟨areaIndex (0,4,9),true,(269367/500000)⟩⟩, .regular ⟨.polynomial 4,[7, 664, 625],⟨areaIndex (0,5,9),true,(6982/15625)⟩⟩,
   .regular ⟨.polynomial 52,[7, 665, 623],⟨areaIndex (0,8,9),true,(394651/1000000)⟩⟩, .regular ⟨.polynomial 54,[660, 40, 10],⟨areaIndex (1,3,9),true,(89027/250000)⟩⟩,
   .regular ⟨.polynomial 55,[648, 644, 12],⟨areaIndex (2,4,8),true,(71641/200000)⟩⟩, .regular ⟨.polynomial 58,[15, 12, 627],⟨areaIndex (3,6,9),true,(70519/200000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(70519/200000)⟩, ⟨areaIndex (2,4,8),true,(71641/200000)⟩, ⟨areaIndex (1,3,9),true,(89027/250000)⟩,
   ⟨areaIndex (0,8,9),true,(394651/1000000)⟩, ⟨areaIndex (0,5,9),true,(6982/15625)⟩, ⟨areaIndex (0,4,9),true,(269367/500000)⟩,
   ⟨areaIndex (0,3,9),true,(231221/500000)⟩, ⟨areaIndex (0,2,5),true,(33103/100000)⟩, ⟨areaIndex (0,1,4),true,(106411/250000)⟩,
   ⟨areaIndex (0,2,4),true,(373111/500000)⟩, ⟨areaIndex (0,2,3),true,(720681/1000000)⟩, ⟨areaIndex (0,7,8),true,(208651/1000000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 59,[634, 14, 631],⟨areaIndex (4,5,7),true,(71641/200000)⟩⟩, .regular ⟨.polynomial 61,[11, 671, 681, 7, 620],⟨areaIndex (0,3,6),true,(55169/250000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 672, 682, 7, 621],⟨areaIndex (0,4,6),true,(23967/100000)⟩⟩, .regular ⟨.polynomial 78,[10, 673, 683, 7, 622],⟨areaIndex (0,5,6),true,(145089/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[13, 656, 36, 659, 625],⟨areaIndex (2,4,9),true,(67637/500000)⟩⟩, .regular ⟨.polynomial 64,[13, 6, 680, 34, 625],⟨areaIndex (1,4,8),true,(21723/100000)⟩⟩,
   .regular ⟨.polynomial 84,[690, 656, 39, 48, 30],⟨areaIndex (1,2,7),true,(33973/200000)⟩⟩, .regular ⟨.polynomial 85,[691, 20, 676, 670, 32],⟨areaIndex (1,7,9),true,(62209/500000)⟩⟩,
   .regular ⟨.polynomial 68,[673, 688, 35, 695, 668, 18, 628],⟨areaIndex (1,3,6),true,(106957/1000000)⟩⟩, .regular ⟨.polynomial 15,[674, 42, 539, 696, 672, 18, 630],⟨areaIndex (1,4,7),true,(39281/250000)⟩⟩,
   .regular ⟨.polynomial 87,[1, 42, 10, 697, 12, 690, 631],⟨areaIndex (1,6,9),true,(126001/1000000)⟩⟩, .regular ⟨.polynomial 17,[691, 1, 682, 40, 44, 671, 636],⟨areaIndex (2,6,7),true,(144447/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(144447/1000000)⟩, ⟨areaIndex (1,6,9),true,(126001/1000000)⟩, ⟨areaIndex (1,4,7),true,(39281/250000)⟩,
   ⟨areaIndex (1,3,6),true,(106957/1000000)⟩, ⟨areaIndex (1,7,9),true,(62209/500000)⟩, ⟨areaIndex (1,2,7),true,(33973/200000)⟩,
   ⟨areaIndex (1,4,8),true,(21723/100000)⟩, ⟨areaIndex (2,4,9),true,(67637/500000)⟩, ⟨areaIndex (0,5,6),true,(145089/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(23967/100000)⟩, ⟨areaIndex (0,3,6),true,(55169/250000)⟩, ⟨areaIndex (4,5,7),true,(71641/200000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 18,[692, 40, 682, 41, 44, 672, 637],⟨areaIndex (2,6,9),true,(192799/1000000)⟩⟩, .regular ⟨.polynomial 70,[11, 663, 29, 22, 684, 668, 33],⟨areaIndex (0,3,7),true,(721/3125)⟩⟩,
   .regular ⟨.polynomial 71,[666, 29, 20, 664, 46, 544, 635],⟨areaIndex (4,7,9),true,(6557/50000)⟩⟩, .regular ⟨.polynomial 26,[670, 686, 692, 3, 24, 31, 636],⟨areaIndex (4,6,7),true,(14641/100000)⟩⟩,
   .regular ⟨.polynomial 29,[701, 13, 676],⟨areaIndex (0,1,4),true,(42567/100000)⟩⟩, .regular ⟨.polynomial 88,[702, 687, 6],⟨areaIndex (0,1,9),true,(312001/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[698, 14, 666],⟨areaIndex (0,2,5),true,(331089/1000000)⟩⟩, .regular ⟨.polynomial 30,[699, 690, 7],⟨areaIndex (0,2,7),true,(330447/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[700, 690, 7],⟨areaIndex (0,2,9),true,(378799/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 690, 34],⟨areaIndex (0,3,9),true,(115621/250000)⟩⟩,
   .regular ⟨.polynomial 75,[37, 691, 7],⟨areaIndex (0,4,9),true,(269393/500000)⟩⟩, .regular ⟨.polynomial 89,[686, 15, 36],⟨areaIndex (1,3,9),true,(178091/500000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(178091/500000)⟩, ⟨areaIndex (0,4,9),true,(269393/500000)⟩, ⟨areaIndex (0,3,9),true,(115621/250000)⟩,
   ⟨areaIndex (0,2,9),true,(378799/1000000)⟩, ⟨areaIndex (0,2,7),true,(330447/1000000)⟩, ⟨areaIndex (0,2,5),true,(331089/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(312001/1000000)⟩, ⟨areaIndex (0,1,4),true,(42567/100000)⟩, ⟨areaIndex (4,6,7),true,(14641/100000)⟩,
   ⟨areaIndex (4,7,9),true,(6557/50000)⟩, ⟨areaIndex (0,3,7),true,(721/3125)⟩, ⟨areaIndex (2,6,9),true,(192799/1000000)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,7), 6,4,5, false⟩,[41, 680, 695, 709, 620, 685, 23],⟨areaIndex (4,5,6),true,(207951/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,3, true⟩,[644, 12, 695, 705, 35, 3],⟨areaIndex (0,3,6),true,(55171/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,4, true⟩,[645, 13, 696, 706, 35, 3],⟨areaIndex (0,4,6),true,(239679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[646, 14, 697, 707, 8, 31],⟨areaIndex (0,5,6),true,(1451/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[647, 15, 698, 708, 648, 23],⟨areaIndex (2,4,6),false,(263741/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[0, 13, 17, 679, 681, 669, 29],⟨areaIndex (3,7,9),true,(138769/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(138769/1000000)⟩, ⟨areaIndex (2,4,6),false,(263741/500000)⟩, ⟨areaIndex (0,5,6),true,(1451/10000)⟩,
   ⟨areaIndex (0,4,6),true,(239679/1000000)⟩, ⟨areaIndex (0,3,6),true,(55171/250000)⟩, ⟨areaIndex (4,5,6),true,(207951/500000)⟩] ++ state51

theorem steps52_checked : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(42567/100000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(279/1000)⟩,
   ⟨areaIndex (0,1,9),true,(312001/1000000)⟩, ⟨areaIndex (0,2,3),true,(720681/1000000)⟩, ⟨areaIndex (0,2,4),true,(373111/500000)⟩,
   ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(330447/1000000)⟩, ⟨areaIndex (0,2,9),true,(378799/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(55171/250000)⟩, ⟨areaIndex (0,3,7),true,(721/3125)⟩, ⟨areaIndex (0,3,9),true,(115621/250000)⟩,
   ⟨areaIndex (0,4,6),true,(239679/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(1451/10000)⟩,
   ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(394651/1000000)⟩, ⟨areaIndex (1,2,7),true,(33973/200000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(178091/500000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(21723/100000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(71641/200000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(70519/200000)⟩,
   ⟨areaIndex (3,7,9),true,(138769/1000000)⟩, ⟨areaIndex (4,5,6),true,(207951/500000)⟩, ⟨areaIndex (4,5,7),true,(71641/200000)⟩,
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
  have hsub : exported.all (state52.contains) = true := by decide +kernel
  intro e he
  exact hb53 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmpmmpmpStage0
