module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpppppmmpmLpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmlpmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(153/500)), ((21139/200000),(72207/125000)), ((651099/1000000),(881577/1000000)), ((21201/40000),(907/1000)), ((651099/1000000),(881577/1000000)), ((813863/1000000),(1)), ((21133/200000),(140679/250000)), ((128101/500000),(774649/1000000)), ((8207/25000),(788577/1000000)), ((212863/1000000),(164277/250000)), ((91009/500000),(579291/1000000)), ((233989/500000),(890073/1000000)), ((799743/1000000),(1)), ((119863/1000000),(549573/1000000))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (1,3,6) true, Bracket.fact (0,4,6) false,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (0,2,6) true, Bracket.fact (2,4,6) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,6,9) true, Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false, Bracket.fact (0,3,6) true,
   Bracket.fact (1,4,6) true, Bracket.fact (0,6,7) false, Bracket.fact (0,6,9) false,
   Bracket.fact (0,6,8) true, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true,
   Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) false, Bracket.fact (3,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(398975719/500000000)⟩, ⟨areaIndex (3,5,9),false,(805760901/1000000000)⟩, ⟨areaIndex (3,4,9),false,(293256787437/1000000000000)⟩,
   ⟨areaIndex (2,5,9),false,(706727430727/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(939447793/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(348901/1000000)⟩, ⟨areaIndex (1,8,9),false,(196712107629/250000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(75554363619/100000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(6052272449/10000000000)⟩,
   ⟨areaIndex (0,8,9),false,(77021/100000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(306540465981/500000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(835827777/1000000000)⟩, ⟨areaIndex (0,1,8),false,(64332039861/125000000000)⟩, ⟨areaIndex (0,1,3),false,(81646407/125000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(137394783913/250000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(347/500)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(279/1000)⟩,
   ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(330669091437/1000000000000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,5),true,(330669091437/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(193459534019/500000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (398975719/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (805760901/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (293256787437/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (706727430727/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (939447793/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (348901/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (196712107629/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (75554363619/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (6052272449/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (77021/100000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (306540465981/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (835827777/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (64332039861/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (81646407/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (137394783913/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,5) true true
      [((-1),[4, 5]), ((1),[0, 4])] (330669091437/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (330669091437/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (193459534019/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,2,3,4,6⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,3,4,5,6⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨9,0,1,2,8⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 3 2 5 7 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 5 0 3 4 6

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 5 0 3 6 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 5 0 4 6 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 7 0 5 8 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,3,4,6)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,6,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,4,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,4,6,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,3,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (2,4,6,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,4,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (3,5,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,5,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (4,5,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def terms34 : SignedPoly := [((1),[(0,7,8),(0,1,8)]), ((-1023/1000),[(0,7,8)]), ((1023/1000),[(1,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,2,5) 6

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,2,8) 6

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,3,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (0,7,8) 6

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,2,4) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,3,4) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,4,8) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,5,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (2,8,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (3,5,7) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (3,5,9) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (4,5,7) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 3 5 0 4 8 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 3 7 0 4 8 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 5 8 1 3 4 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 7 9 2 3 4 5

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (0,1,3,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,2,3,4)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (0,3,4,9)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (0,3,5,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (1,3,5,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def terms63 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation64 : Relation := .fan (1,3,5) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨0,1,2,8,9⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 4 7 2 3 5 9

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (1,3,7,8)

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (0,3,8,9)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (3,5,6,8)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .fan (0,5,7) 6

def clause72 : Clause := [(relation72.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   clause63_holds S hs,
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[20, 65, 45],⟨areaIndex (0,2,7),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[18, 69, 34],⟨areaIndex (0,5,8),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 45, 32],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[84, 66, 83, 76, 23],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 4,[81, 70, 80, 74, 22],⟨areaIndex (0,2,6),true,(163967/1000000)⟩⟩, .regular ⟨.polynomial 5,[76, 71, 75, 72, 23],⟨areaIndex (0,5,6),true,(77717/500000)⟩⟩,
   .regular ⟨.polynomial 6,[59, 56, 58, 57, 17],⟨areaIndex (1,5,7),true,(191089/1000000)⟩⟩, .regular ⟨.polynomial 7,[88, 53, 82, 63, 27],⟨areaIndex (1,2,5),true,(177861/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[84, 48, 82, 53, 5],⟨areaIndex (0,2,7),true,(130091/1000000)⟩⟩, .regular ⟨.polynomial 9,[1, 56, 64, 57, 12],⟨areaIndex (1,2,3),true,(11473/100000)⟩⟩,
   .regular ⟨.polynomial 10,[59, 52, 57, 56, 15],⟨areaIndex (2,4,9),true,(103871/1000000)⟩⟩, .regular ⟨.polynomial 11,[1, 46, 65, 58, 17],⟨areaIndex (1,3,9),true,(104949/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(104949/1000000)⟩, ⟨areaIndex (2,4,9),true,(103871/1000000)⟩, ⟨areaIndex (1,2,3),true,(11473/100000)⟩,
   ⟨areaIndex (0,2,7),true,(130091/1000000)⟩, ⟨areaIndex (1,2,5),true,(177861/1000000)⟩, ⟨areaIndex (1,5,7),true,(191089/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(77717/500000)⟩, ⟨areaIndex (0,2,6),true,(163967/1000000)⟩, ⟨areaIndex (0,1,9),true,(25661/250000)⟩,
   ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (0,5,8),false,(508137/1000000)⟩, ⟨areaIndex (0,2,7),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[2, 46, 64, 60, 22],⟨areaIndex (2,3,7),true,(9751/100000)⟩⟩, .regular ⟨.polynomial 13,[84, 38, 75, 46, 14],⟨areaIndex (0,5,8),true,(160201/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[60, 39, 56, 44, 14],⟨areaIndex (2,5,8),true,(113401/1000000)⟩⟩, .regular ⟨.polynomial 15,[80, 55, 74, 60, 14],⟨areaIndex (4,7,8),true,(101837/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[84, 43, 75, 49, 14],⟨areaIndex (3,7,8),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 17,[85, 42, 74, 50, 15],⟨areaIndex (3,8,9),true,(178079/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[14, 56, 75, 73, 25],⟨areaIndex (0,2,9),true,(118421/1000000)⟩⟩, .regular ⟨.polynomial 19,[46, 9, 59, 72, 4, 71, 28],⟨areaIndex (2,5,7),true,(22701/200000)⟩⟩,
   .regular ⟨.polynomial 20,[92, 64, 86, 68, 90, 66, 39],⟨areaIndex (3,4,6),true,(39961/200000)⟩⟩, .regular ⟨.polynomial 21,[91, 6, 81, 69, 89, 65, 40],⟨areaIndex (3,6,8),true,(26043/200000)⟩⟩,
   .regular ⟨.polynomial 22,[88, 2, 83, 68, 87, 66, 41],⟨areaIndex (4,6,7),true,(130227/1000000)⟩⟩, .regular ⟨.polynomial 23,[9, 62, 48, 14, 85, 63, 35],⟨areaIndex (2,5,7),true,(118849/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(118849/1000000)⟩, ⟨areaIndex (4,6,7),true,(130227/1000000)⟩, ⟨areaIndex (3,6,8),true,(26043/200000)⟩,
   ⟨areaIndex (3,4,6),true,(39961/200000)⟩, ⟨areaIndex (2,5,7),true,(22701/200000)⟩, ⟨areaIndex (0,2,9),true,(118421/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(178079/1000000)⟩, ⟨areaIndex (3,7,8),true,(51063/500000)⟩, ⟨areaIndex (4,7,8),true,(101837/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(113401/1000000)⟩, ⟨areaIndex (0,5,8),true,(160201/1000000)⟩, ⟨areaIndex (2,3,7),true,(9751/100000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[94, 90, 3],⟨areaIndex (0,3,4),true,(77161/200000)⟩⟩, .regular ⟨.polynomial 25,[95, 85, 3],⟨areaIndex (0,3,8),true,(63243/200000)⟩⟩,
   .regular ⟨.polynomial 26,[90, 12, 56],⟨areaIndex (0,4,5),true,(346201/1000000)⟩⟩, .regular ⟨.polynomial 27,[93, 88, 4],⟨areaIndex (0,4,7),true,(316227/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 68, 11],⟨areaIndex (2,3,8),true,(73159/250000)⟩⟩, .regular ⟨.polynomial 29,[74, 70, 6],⟨areaIndex (2,4,6),true,(316227/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[75, 70, 14],⟨areaIndex (2,4,8),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 31,[64, 14, 58],⟨areaIndex (3,5,7),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 32,[65, 14, 57],⟨areaIndex (3,5,9),true,(364079/1000000)⟩⟩, .regular ⟨.polynomial 33,[63, 17, 60],⟨areaIndex (4,5,7),true,(287837/1000000)⟩⟩,
   .support 34 ⟨areaIndex (0,7,8), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [93, 56] ⟨areaIndex (1,7,8),true,(138639/1000000)⟩, .regular ⟨.polynomial 35,[72],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,7,8),true,(138639/1000000)⟩, ⟨areaIndex (4,5,7),true,(287837/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(364079/1000000)⟩, ⟨areaIndex (3,5,7),true,(144063/500000)⟩, ⟨areaIndex (2,4,8),true,(287837/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(316227/1000000)⟩, ⟨areaIndex (2,3,8),true,(73159/250000)⟩, ⟨areaIndex (0,4,7),true,(316227/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(346201/1000000)⟩, ⟨areaIndex (0,3,8),true,(63243/200000)⟩, ⟨areaIndex (0,3,4),true,(77161/200000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[84],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 36,[83],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[61, 90, 107, 116, 13, 92],⟨areaIndex (3,4,7),true,(1479/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[59, 84, 11, 30, 102, 28],⟨areaIndex (4,7,9),true,(110471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[59, 84, 34, 35, 99, 80, 67],⟨areaIndex (6,7,8),true,(115293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,0,5, true⟩,[59, 20, 107, 111, 112, 14],⟨areaIndex (0,5,6),true,(157791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,2,3, true⟩,[60, 21, 108, 112, 63, 4],⟨areaIndex (2,3,6),false,(157167/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,4,5, true⟩,[61, 22, 109, 113, 58, 6],⟨areaIndex (4,5,6),false,(586927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[61, 77, 30, 18, 61],⟨areaIndex (0,5,8),false,(235461/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[60, 75, 31, 109, 114, 6, 13],⟨areaIndex (3,7,8),true,(116729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[60, 6, 104, 18, 127, 102, 101],⟨areaIndex (1,2,7),true,(112653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[59, 71, 105, 106, 22, 83, 82],⟨areaIndex (3,4,7),true,(25671/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(25671/200000)⟩, ⟨areaIndex (1,2,7),true,(112653/1000000)⟩, ⟨areaIndex (3,7,8),true,(116729/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(235461/500000)⟩, ⟨areaIndex (4,5,6),false,(586927/1000000)⟩, ⟨areaIndex (2,3,6),false,(157167/250000)⟩,
   ⟨areaIndex (0,5,6),true,(157791/1000000)⟩, ⟨areaIndex (6,7,8),true,(115293/1000000)⟩, ⟨areaIndex (4,7,9),true,(110471/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(1479/15625)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,4,5, true⟩,[59, 0, 98, 100, 56, 11],⟨areaIndex (4,5,7),false,(657669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[59, 17, 42, 101, 39, 97],⟨areaIndex (2,3,7),true,(98567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[59, 4, 15, 102, 105, 97, 88],⟨areaIndex (2,7,9),true,(57947/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[15, 84, 36, 22, 32, 67, 64],⟨areaIndex (0,8,9),false,(383061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[16, 85, 37, 23, 101, 56],⟨areaIndex (2,4,8),false,(166539/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[10, 85, 94, 3, 22, 89, 82],⟨areaIndex (4,7,8),true,(60911/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[58, 20, 30, 99, 101, 89, 21],⟨areaIndex (3,7,9),true,(30399/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[59, 85, 40, 24, 17, 18],⟨areaIndex (3,4,8),false,(133319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[60, 86, 41, 25, 103, 91, 23],⟨areaIndex (3,8,9),true,(181507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[4, 3, 97, 102, 19, 1],⟨areaIndex (3,4,7),false,(128893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[59, 83, 1, 91, 68, 46],⟨areaIndex (1,3,8),false,(749489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[60, 84, 2, 92, 23, 106],⟨areaIndex (2,3,8),false,(686897/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(686897/1000000)⟩, ⟨areaIndex (1,3,8),false,(749489/1000000)⟩, ⟨areaIndex (3,4,7),false,(128893/500000)⟩,
   ⟨areaIndex (3,8,9),true,(181507/1000000)⟩, ⟨areaIndex (3,4,8),false,(133319/500000)⟩, ⟨areaIndex (3,7,9),true,(30399/250000)⟩,
   ⟨areaIndex (4,7,8),true,(60911/500000)⟩, ⟨areaIndex (2,4,8),false,(166539/250000)⟩, ⟨areaIndex (0,8,9),false,(383061/500000)⟩,
   ⟨areaIndex (2,7,9),true,(57947/500000)⟩, ⟨areaIndex (2,3,7),true,(98567/1000000)⟩, ⟨areaIndex (4,5,7),false,(657669/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[61, 85, 3, 93, 109, 64, 49],⟨areaIndex (2,4,8),false,(652419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[17, 89, 90, 91, 13, 29, 93],⟨areaIndex (3,7,8),true,(1619/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[13, 89, 8, 92, 32, 106, 103],⟨areaIndex (2,6,8),true,(62283/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[14, 90, 9, 93, 26, 5],⟨areaIndex (3,4,8),false,(31989/125000)⟩⟩,
   .regular ⟨.polynomial 37,[29, 91],⟨areaIndex (1,3,5),true,(738489/1000000)⟩⟩, .regular ⟨.polynomial 38,[60, 23, 109],⟨areaIndex (0,2,5),true,(207379/500000)⟩⟩,
   .regular ⟨.polynomial 39,[61, 126, 3],⟨areaIndex (0,2,8),true,(381533/1000000)⟩⟩, .regular ⟨.polynomial 40,[136, 125, 12],⟨areaIndex (0,3,9),true,(76899/250000)⟩⟩,
   .regular ⟨.polynomial 41,[129, 128, 27],⟨areaIndex (0,7,8),true,(301293/1000000)⟩⟩, .regular ⟨.polynomial 42,[22, 119, 114],⟨areaIndex (1,2,4),true,(298653/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[122, 120, 22],⟨areaIndex (1,3,4),true,(62871/200000)⟩⟩, .regular ⟨.polynomial 44,[116, 111, 17],⟨areaIndex (2,4,8),true,(153911/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(153911/500000)⟩, ⟨areaIndex (1,3,4),true,(62871/200000)⟩, ⟨areaIndex (1,2,4),true,(298653/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(301293/1000000)⟩, ⟨areaIndex (0,3,9),true,(76899/250000)⟩, ⟨areaIndex (0,2,8),true,(381533/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(207379/500000)⟩, ⟨areaIndex (1,3,5),true,(738489/1000000)⟩, ⟨areaIndex (3,4,8),false,(31989/125000)⟩,
   ⟨areaIndex (2,6,8),true,(62283/500000)⟩, ⟨areaIndex (3,7,8),true,(1619/12500)⟩, ⟨areaIndex (2,4,8),false,(652419/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[48, 21, 98],⟨areaIndex (2,5,9),true,(327743/1000000)⟩⟩, .regular ⟨.polynomial 46,[113, 22, 97],⟨areaIndex (2,8,9),true,(150947/500000)⟩⟩,
   .regular ⟨.polynomial 47,[107, 12, 101],⟨areaIndex (3,5,7),true,(986/3125)⟩⟩, .regular ⟨.polynomial 48,[108, 18, 100],⟨areaIndex (3,5,9),true,(367507/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[106, 22, 103],⟨areaIndex (4,5,7),true,(153911/500000)⟩⟩, .regular ⟨.polynomial 3,[158, 140, 157, 58, 97],⟨areaIndex (0,1,9),true,(110689/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[53, 135, 10, 142, 92],⟨areaIndex (0,3,8),true,(168357/500000)⟩⟩, .regular ⟨.polynomial 7,[160, 125, 13, 9, 99],⟨areaIndex (1,2,5),true,(5343/25000)⟩⟩,
   .regular ⟨.polynomial 8,[156, 120, 13, 125, 19],⟨areaIndex (0,2,7),true,(153313/1000000)⟩⟩, .regular ⟨.polynomial 9,[1, 128, 136, 129, 84],⟨areaIndex (1,2,3),true,(119449/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[131, 9, 129, 128, 46],⟨areaIndex (2,4,9),true,(113951/1000000)⟩⟩, .regular ⟨.polynomial 12,[1, 8, 135, 131, 93],⟨areaIndex (2,3,7),true,(20649/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(20649/200000)⟩, ⟨areaIndex (2,4,9),true,(113951/1000000)⟩, ⟨areaIndex (1,2,3),true,(119449/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(153313/1000000)⟩, ⟨areaIndex (1,2,5),true,(5343/25000)⟩, ⟨areaIndex (0,3,8),true,(168357/500000)⟩,
   ⟨areaIndex (0,1,9),true,(110689/1000000)⟩, ⟨areaIndex (4,5,7),true,(153911/500000)⟩, ⟨areaIndex (3,5,9),true,(367507/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(986/3125)⟩, ⟨areaIndex (2,8,9),true,(150947/500000)⟩, ⟨areaIndex (2,5,9),true,(327743/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 51,[160, 119, 59, 1, 98],⟨areaIndex (2,3,4),true,(123281/1000000)⟩⟩, .regular ⟨.polynomial 14,[131, 110, 12, 115, 85],⟨areaIndex (2,5,8),true,(59541/500000)⟩⟩,
   .regular ⟨.polynomial 52,[155, 136, 58, 138, 28],⟨areaIndex (0,1,7),true,(73817/500000)⟩⟩, .regular ⟨.polynomial 53,[139, 10, 137, 12, 29],⟨areaIndex (1,5,7),true,(224879/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 113, 145, 121, 43],⟨areaIndex (3,8,9),true,(4071/20000)⟩⟩, .regular ⟨.polynomial 18,[11, 15, 146, 144, 96],⟨areaIndex (0,2,9),true,(62247/500000)⟩⟩,
   .regular ⟨.polynomial 19,[117, 8, 130, 25, 4, 142, 31],⟨areaIndex (2,5,7),true,(121233/1000000)⟩⟩, .regular ⟨.polynomial 20,[66, 135, 157, 139, 161, 137, 110],⟨areaIndex (3,4,6),true,(212607/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[158, 1, 153, 138, 64, 136, 111],⟨areaIndex (4,6,7),true,(2119/15625)⟩⟩, .regular ⟨.polynomial 23,[79, 42, 118, 12, 155, 133, 41],⟨areaIndex (2,5,7),true,(127089/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[158, 18, 151, 131, 157, 127, 111],⟨areaIndex (4,8,9),true,(23187/125000)⟩⟩, .regular ⟨.polynomial 55,[159, 40, 0, 164, 152, 47, 109],⟨areaIndex (3,7,8),true,(66829/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(66829/500000)⟩, ⟨areaIndex (4,8,9),true,(23187/125000)⟩, ⟨areaIndex (2,5,7),true,(127089/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(2119/15625)⟩, ⟨areaIndex (3,4,6),true,(212607/1000000)⟩, ⟨areaIndex (2,5,7),true,(121233/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(62247/500000)⟩, ⟨areaIndex (3,8,9),true,(4071/20000)⟩, ⟨areaIndex (1,5,7),true,(224879/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(73817/500000)⟩, ⟨areaIndex (2,5,8),true,(59541/500000)⟩, ⟨areaIndex (2,3,4),true,(123281/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 56,[25, 123, 146, 129, 148, 126, 38],⟨areaIndex (1,5,8),true,(18051/100000)⟩⟩, .regular ⟨.polynomial 57,[12, 123, 134, 46, 143, 42, 61],⟨areaIndex (4,7,9),true,(29391/250000)⟩⟩,
   .regular ⟨.polynomial 58,[11, 167, 150],⟨areaIndex (0,1,3),true,(166817/500000)⟩⟩, .regular ⟨.polynomial 59,[119, 74, 61],⟨areaIndex (0,2,3),false,(200443/250000)⟩⟩,
   .regular ⟨.polynomial 24,[170, 166, 8],⟨areaIndex (0,3,4),true,(398607/1000000)⟩⟩, .regular ⟨.polynomial 60,[0, 115, 103],⟨areaIndex (0,3,9),false,(774787/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[119, 23, 135],⟨areaIndex (0,5,8),false,(450423/1000000)⟩⟩, .regular ⟨.polynomial 27,[169, 164, 10],⟨areaIndex (0,4,7),true,(20101/62500)⟩⟩,
   .regular ⟨.polynomial 62,[114, 7, 137],⟨areaIndex (1,3,8),false,(716661/1000000)⟩⟩, .regular ⟨.polynomial 28,[21, 145, 9],⟨areaIndex (2,3,8),true,(329903/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[139, 10, 133],⟨areaIndex (3,5,7),true,(159829/500000)⟩⟩, .regular ⟨.polynomial 32,[140, 18, 132],⟨areaIndex (3,5,9),true,(7791/20000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(7791/20000)⟩, ⟨areaIndex (3,5,7),true,(159829/500000)⟩, ⟨areaIndex (2,3,8),true,(329903/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(716661/1000000)⟩, ⟨areaIndex (0,4,7),true,(20101/62500)⟩, ⟨areaIndex (0,5,8),false,(450423/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(774787/1000000)⟩, ⟨areaIndex (0,3,4),true,(398607/1000000)⟩, ⟨areaIndex (0,2,3),false,(200443/250000)⟩,
   ⟨areaIndex (0,1,3),true,(166817/500000)⟩, ⟨areaIndex (4,7,9),true,(29391/250000)⟩, ⟨areaIndex (1,5,8),true,(18051/100000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.support 34 ⟨areaIndex (0,7,8), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [39, 130] ⟨areaIndex (1,7,8),true,(37429/250000)⟩, .support 63 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [39, 120] ⟨areaIndex (1,2,3),true,(121963/1000000)⟩,
   .regular ⟨.polynomial 36,[25],⟨areaIndex (2,4,5),false,(876719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[130, 155, 69, 106, 42, 151, 138],⟨areaIndex (6,7,8),true,(23593/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,2,3, true⟩,[130, 20, 178, 182, 12, 74],⟨areaIndex (2,3,6),false,(37809/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[130, 146, 99, 34, 13, 132],⟨areaIndex (0,2,8),false,(353579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[128, 16, 172, 10, 195, 44, 169],⟨areaIndex (1,2,7),true,(11473/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[63, 139, 173, 46, 14, 151, 150],⟨areaIndex (3,4,7),true,(130097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[126, 9, 28, 168, 6, 164],⟨areaIndex (2,3,7),true,(26139/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[12, 21, 8, 169, 172, 164, 43],⟨areaIndex (2,7,9),true,(120107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[82, 151, 32, 12, 28, 16, 131],⟨areaIndex (0,8,9),false,(152659/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[6, 151, 160, 2, 47, 155, 148],⟨areaIndex (4,7,8),true,(5041/40000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(5041/40000)⟩, ⟨areaIndex (0,8,9),false,(152659/200000)⟩, ⟨areaIndex (2,7,9),true,(120107/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(26139/250000)⟩, ⟨areaIndex (3,4,7),true,(130097/1000000)⟩, ⟨areaIndex (1,2,7),true,(11473/100000)⟩,
   ⟨areaIndex (0,2,8),false,(353579/500000)⟩, ⟨areaIndex (2,3,6),false,(37809/62500)⟩, ⟨areaIndex (6,7,8),true,(23593/200000)⟩,
   ⟨areaIndex (2,4,5),false,(876719/1000000)⟩, ⟨areaIndex (1,2,3),true,(121963/1000000)⟩, ⟨areaIndex (1,7,8),true,(37429/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[60, 24, 160, 3, 40, 55, 23],⟨areaIndex (1,5,7),true,(262517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 44, 27, 166, 85, 158],⟨areaIndex (3,5,7),false,(665829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 45, 28, 167, 169, 157, 14],⟨areaIndex (3,7,9),true,(124457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[12, 46, 29, 168, 12],⟨areaIndex (4,5,7),false,(65663/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[63, 4, 164, 169, 86, 60],⟨areaIndex (3,4,7),false,(255241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 152, 29, 158, 26, 204, 38],⟨areaIndex (0,1,8),true,(134241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[127, 151, 37, 159, 41, 15, 43],⟨areaIndex (2,4,8),false,(646959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[83, 155, 156, 157, 11, 20, 159],⟨areaIndex (3,7,8),true,(16849/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[4, 155, 8, 158, 91, 3],⟨areaIndex (3,4,8),false,(15967/62500)⟩⟩, .regular ⟨.polynomial 37,[20, 156],⟨areaIndex (1,3,5),true,(374783/500000)⟩⟩,
   .regular ⟨.polynomial 40,[199, 188, 7],⟨areaIndex (0,3,9),true,(310457/1000000)⟩⟩, .regular ⟨.polynomial 41,[192, 191, 19],⟨areaIndex (0,7,8),true,(60793/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(60793/200000)⟩, ⟨areaIndex (0,3,9),true,(310457/1000000)⟩, ⟨areaIndex (1,3,5),true,(374783/500000)⟩,
   ⟨areaIndex (3,4,8),false,(15967/62500)⟩, ⟨areaIndex (3,7,8),true,(16849/125000)⟩, ⟨areaIndex (2,4,8),false,(646959/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(134241/1000000)⟩, ⟨areaIndex (3,4,7),false,(255241/1000000)⟩, ⟨areaIndex (4,5,7),false,(65663/100000)⟩,
   ⟨areaIndex (3,7,9),true,(124457/1000000)⟩, ⟨areaIndex (3,5,7),false,(665829/1000000)⟩, ⟨areaIndex (1,5,7),true,(262517/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 42,[17, 182, 177],⟨areaIndex (1,2,4),true,(30073/100000)⟩⟩, .regular ⟨.polynomial 43,[185, 183, 17],⟨areaIndex (1,3,4),true,(316097/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[144, 186, 13],⟨areaIndex (3,5,7),false,(317327/500000)⟩⟩, .regular ⟨.polynomial 44,[180, 175, 15],⟨areaIndex (2,4,8),true,(12481/40000)⟩⟩,
   .regular ⟨.polynomial 45,[42, 18, 162],⟨areaIndex (2,5,9),true,(85049/250000)⟩⟩, .regular ⟨.polynomial 46,[177, 19, 161],⟨areaIndex (2,8,9),true,(306107/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[171, 10, 165],⟨areaIndex (3,5,7),true,(40099/125000)⟩⟩, .regular ⟨.polynomial 49,[169, 19, 166],⟨areaIndex (4,5,7),true,(12481/40000)⟩⟩,
   .regular ⟨.polynomial 65,[221, 197, 14, 50, 26],⟨areaIndex (0,1,9),true,(57451/500000)⟩⟩, .regular ⟨.polynomial 50,[40, 198, 10, 205, 155],⟨areaIndex (0,3,8),true,(347111/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[223, 188, 76, 9, 162],⟨areaIndex (1,2,5),true,(214697/1000000)⟩⟩, .regular ⟨.polynomial 10,[58, 6, 190, 189, 107],⟨areaIndex (2,4,9),true,(117399/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(117399/1000000)⟩, ⟨areaIndex (1,2,5),true,(214697/1000000)⟩, ⟨areaIndex (0,3,8),true,(347111/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(57451/500000)⟩, ⟨areaIndex (4,5,7),true,(12481/40000)⟩, ⟨areaIndex (3,5,7),true,(40099/125000)⟩,
   ⟨areaIndex (2,8,9),true,(306107/1000000)⟩, ⟨areaIndex (2,5,9),true,(85049/250000)⟩, ⟨areaIndex (2,4,8),true,(12481/40000)⟩,
   ⟨areaIndex (3,5,7),false,(317327/500000)⟩, ⟨areaIndex (1,3,4),true,(316097/1000000)⟩, ⟨areaIndex (1,2,4),true,(30073/100000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 66,[213, 177, 2, 5, 161],⟨areaIndex (3,7,8),true,(136341/1000000)⟩⟩, .regular ⟨.polynomial 12,[35, 6, 197, 193, 155],⟨areaIndex (2,3,7),true,(20939/200000)⟩⟩,
   .regular ⟨.polynomial 51,[222, 181, 45, 2, 160],⟨areaIndex (2,3,4),true,(253/2000)⟩⟩, .regular ⟨.polynomial 14,[193, 172, 10, 177, 147],⟨areaIndex (2,5,8),true,(120533/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[217, 198, 44, 200, 23],⟨areaIndex (0,1,7),true,(15107/100000)⟩⟩, .regular ⟨.polynomial 17,[7, 174, 206, 182, 46],⟨areaIndex (3,8,9),true,(2687/12500)⟩⟩,
   .regular ⟨.polynomial 18,[9, 12, 207, 205, 157],⟨areaIndex (0,2,9),true,(63363/500000)⟩⟩, .regular ⟨.polynomial 19,[178, 41, 191, 21, 3, 203, 46],⟨areaIndex (2,5,7),true,(64369/500000)⟩⟩,
   .regular ⟨.polynomial 20,[51, 196, 218, 200, 222, 198, 171],⟨areaIndex (3,4,6),true,(214141/1000000)⟩⟩, .regular ⟨.polynomial 22,[219, 1, 214, 199, 49, 197, 172],⟨areaIndex (4,6,7),true,(137161/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[46, 199, 17, 38, 201, 14, 118],⟨areaIndex (4,7,9),true,(120733/1000000)⟩⟩, .regular ⟨.polynomial 56,[21, 182, 205, 188, 207, 185, 30],⟨areaIndex (1,5,8),true,(5717/31250)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(5717/31250)⟩, ⟨areaIndex (4,7,9),true,(120733/1000000)⟩, ⟨areaIndex (4,6,7),true,(137161/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(214141/1000000)⟩, ⟨areaIndex (2,5,7),true,(64369/500000)⟩, ⟨areaIndex (0,2,9),true,(63363/500000)⟩,
   ⟨areaIndex (3,8,9),true,(2687/12500)⟩, ⟨areaIndex (0,1,7),true,(15107/100000)⟩, ⟨areaIndex (2,5,8),true,(120533/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(253/2000)⟩, ⟨areaIndex (2,3,7),true,(20939/200000)⟩, ⟨areaIndex (3,7,8),true,(136341/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 58,[7, 225, 208],⟨areaIndex (0,1,3),true,(33707/100000)⟩⟩, .regular ⟨.polynomial 59,[177, 56, 119],⟨areaIndex (0,2,3),false,(78897/100000)⟩⟩,
   .regular ⟨.polynomial 24,[228, 224, 5],⟨areaIndex (0,3,4),true,(400141/1000000)⟩⟩, .regular ⟨.polynomial 60,[0, 173, 161],⟨areaIndex (0,3,9),false,(773253/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[177, 18, 193],⟨areaIndex (0,5,8),false,(220013/500000)⟩⟩, .regular ⟨.polynomial 27,[227, 222, 7],⟨areaIndex (0,4,7),true,(323161/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[172, 6, 195],⟨areaIndex (1,3,8),false,(714227/1000000)⟩⟩, .regular ⟨.polynomial 28,[17, 203, 18],⟨areaIndex (2,3,8),true,(83509/250000)⟩⟩,
   .regular ⟨.polynomial 31,[197, 19, 191],⟨areaIndex (3,5,7),true,(322341/1000000)⟩⟩, .regular ⟨.polynomial 32,[198, 15, 190],⟨areaIndex (3,5,9),true,(1253/3125)⟩⟩,
   .support 34 ⟨areaIndex (0,7,8), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [34, 188] ⟨areaIndex (1,7,8),true,(37761/250000)⟩, .support 63 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [34, 178] ⟨areaIndex (1,2,3),true,(30703/250000)⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(30703/250000)⟩, ⟨areaIndex (1,7,8),true,(37761/250000)⟩, ⟨areaIndex (3,5,9),true,(1253/3125)⟩,
   ⟨areaIndex (3,5,7),true,(322341/1000000)⟩, ⟨areaIndex (2,3,8),true,(83509/250000)⟩, ⟨areaIndex (1,3,8),false,(714227/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(323161/1000000)⟩, ⟨areaIndex (0,5,8),false,(220013/500000)⟩, ⟨areaIndex (0,3,9),false,(773253/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(400141/1000000)⟩, ⟨areaIndex (0,2,3),false,(78897/100000)⟩, ⟨areaIndex (0,1,3),true,(33707/100000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 36,[21],⟨areaIndex (2,4,5),false,(1747/2000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[188, 213, 127, 164, 37, 209, 196],⟨areaIndex (6,7,8),true,(59143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,2,3, true⟩,[188, 17, 236, 240, 12, 132],⟨areaIndex (2,3,6),false,(298013/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[188, 204, 157, 29, 13, 190],⟨areaIndex (0,2,8),false,(175113/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,7, true⟩,[189, 205, 158, 30, 241, 7],⟨areaIndex (3,7,8),true,(17119/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[187, 18, 231, 11, 254, 40, 228],⟨areaIndex (1,2,7),true,(114949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[55, 198, 232, 42, 15, 210, 209],⟨areaIndex (3,4,7),true,(65211/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[185, 10, 54, 227, 7, 223],⟨areaIndex (2,3,7),true,(105163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[13, 3, 9, 228, 231, 223, 38],⟨areaIndex (2,7,9),true,(30187/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[141, 210, 29, 13, 26, 17, 190],⟨areaIndex (0,8,9),false,(381347/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[7, 210, 219, 2, 42, 214, 207],⟨areaIndex (4,7,8),true,(5087/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[119, 6, 219, 3, 36, 49, 23],⟨areaIndex (1,5,7),true,(26599/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(26599/100000)⟩, ⟨areaIndex (4,7,8),true,(5087/40000)⟩, ⟨areaIndex (0,8,9),false,(381347/500000)⟩,
   ⟨areaIndex (2,7,9),true,(30187/250000)⟩, ⟨areaIndex (2,3,7),true,(105163/1000000)⟩, ⟨areaIndex (3,4,7),true,(65211/500000)⟩,
   ⟨areaIndex (1,2,7),true,(114949/1000000)⟩, ⟨areaIndex (3,7,8),true,(17119/125000)⟩, ⟨areaIndex (0,2,8),false,(175113/250000)⟩,
   ⟨areaIndex (2,3,6),false,(298013/500000)⟩, ⟨areaIndex (6,7,8),true,(59143/500000)⟩, ⟨areaIndex (2,4,5),false,(1747/2000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 40, 28, 225, 227, 215, 14],⟨areaIndex (3,7,9),true,(125787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[54, 2, 221, 226, 143, 52],⟨areaIndex (3,4,7),false,(1019/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[47, 209, 9, 215, 25, 261, 33],⟨areaIndex (0,1,8),true,(68637/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[48, 210, 10, 216, 146, 1],⟨areaIndex (3,4,8),false,(5073/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[185, 209, 34, 217, 37, 15, 40],⟨areaIndex (2,4,8),false,(643713/1000000)⟩⟩, .regular ⟨.polynomial 37,[18, 212],⟨areaIndex (1,3,5),true,(375447/500000)⟩⟩,
   .regular ⟨.polynomial 40,[255, 244, 5],⟨areaIndex (0,3,9),true,(311787/1000000)⟩⟩, .regular ⟨.polynomial 41,[248, 247, 17],⟨areaIndex (0,7,8),true,(152143/500000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 238, 233],⟨areaIndex (1,2,4),true,(300949/1000000)⟩⟩, .regular ⟨.polynomial 43,[241, 239, 14],⟨areaIndex (1,3,4),true,(158211/500000)⟩⟩,
   .regular ⟨.polynomial 64,[200, 242, 10],⟨areaIndex (3,5,7),false,(631181/1000000)⟩⟩, .regular ⟨.polynomial 44,[236, 231, 12],⟨areaIndex (2,4,8),true,(12527/40000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(12527/40000)⟩, ⟨areaIndex (3,5,7),false,(631181/1000000)⟩, ⟨areaIndex (1,3,4),true,(158211/500000)⟩,
   ⟨areaIndex (1,2,4),true,(300949/1000000)⟩, ⟨areaIndex (0,7,8),true,(152143/500000)⟩, ⟨areaIndex (0,3,9),true,(311787/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(375447/500000)⟩, ⟨areaIndex (2,4,8),false,(643713/1000000)⟩, ⟨areaIndex (3,4,8),false,(5073/20000)⟩,
   ⟨areaIndex (0,1,8),true,(68637/500000)⟩, ⟨areaIndex (3,4,7),false,(1019/4000)⟩, ⟨areaIndex (3,7,9),true,(125787/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 45,[40, 15, 218],⟨areaIndex (2,5,9),true,(171243/500000)⟩⟩, .regular ⟨.polynomial 46,[233, 16, 217],⟨areaIndex (2,8,9),true,(76687/250000)⟩⟩,
   .regular ⟨.polynomial 47,[227, 21, 221],⟨areaIndex (3,5,7),true,(40369/125000)⟩⟩, .regular ⟨.polynomial 49,[225, 16, 222],⟨areaIndex (4,5,7),true,(12527/40000)⟩⟩,
   .regular ⟨.polynomial 65,[277, 253, 13, 45, 24],⟨areaIndex (0,1,9),true,(116979/1000000)⟩⟩, .regular ⟨.polynomial 50,[38, 254, 10, 261, 211],⟨areaIndex (0,3,8),true,(348461/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[279, 244, 132, 9, 218],⟨areaIndex (1,2,5),true,(537/2500)⟩⟩, .regular ⟨.polynomial 10,[52, 6, 246, 245, 163],⟨areaIndex (2,4,9),true,(59463/500000)⟩⟩,
   .regular ⟨.polynomial 12,[32, 5, 252, 248, 210],⟨areaIndex (2,3,7),true,(52619/500000)⟩⟩, .regular ⟨.polynomial 51,[277, 236, 42, 1, 215],⟨areaIndex (2,3,4),true,(127399/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[250, 229, 50, 235, 11],⟨areaIndex (2,5,8),true,(15153/125000)⟩⟩, .regular ⟨.polynomial 52,[272, 253, 41, 255, 21],⟨areaIndex (0,1,7),true,(6077/40000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(6077/40000)⟩, ⟨areaIndex (2,5,8),true,(15153/125000)⟩, ⟨areaIndex (2,3,4),true,(127399/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(52619/500000)⟩, ⟨areaIndex (2,4,9),true,(59463/500000)⟩, ⟨areaIndex (1,2,5),true,(537/2500)⟩,
   ⟨areaIndex (0,3,8),true,(348461/1000000)⟩, ⟨areaIndex (0,1,9),true,(116979/1000000)⟩, ⟨areaIndex (4,5,7),true,(12527/40000)⟩,
   ⟨areaIndex (3,5,7),true,(40369/125000)⟩, ⟨areaIndex (2,8,9),true,(76687/250000)⟩, ⟨areaIndex (2,5,9),true,(171243/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 16,[6, 231, 16, 237, 43],⟨areaIndex (3,7,8),true,(68979/500000)⟩⟩, .regular ⟨.polynomial 17,[7, 230, 262, 238, 44],⟨areaIndex (3,8,9),true,(8813/40000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 12, 263, 261, 213],⟨areaIndex (0,2,9),true,(127629/1000000)⟩⟩, .regular ⟨.polynomial 19,[234, 39, 247, 21, 4, 259, 44],⟨areaIndex (2,5,7),true,(2591/20000)⟩⟩,
   .regular ⟨.polynomial 20,[49, 252, 274, 256, 278, 254, 227],⟨areaIndex (3,4,6),true,(8573/40000)⟩⟩, .regular ⟨.polynomial 22,[275, 1, 270, 255, 47, 253, 228],⟨areaIndex (4,6,7),true,(34361/250000)⟩⟩,
   .regular ⟨.polynomial 67,[44, 255, 17, 35, 257, 14, 174],⟨areaIndex (4,7,9),true,(15309/125000)⟩⟩, .regular ⟨.polynomial 56,[21, 238, 261, 244, 263, 241, 29],⟨areaIndex (1,5,8),true,(22927/125000)⟩⟩,
   .regular ⟨.polynomial 58,[8, 281, 264],⟨areaIndex (0,1,3),true,(13517/40000)⟩⟩, .regular ⟨.polynomial 59,[233, 54, 175],⟨areaIndex (0,2,3),false,(196859/250000)⟩⟩,
   .regular ⟨.polynomial 24,[284, 280, 5],⟨areaIndex (0,3,4),true,(16013/40000)⟩⟩, .regular ⟨.polynomial 60,[0, 229, 217],⟨areaIndex (0,3,9),false,(773069/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,9),false,(773069/1000000)⟩, ⟨areaIndex (0,3,4),true,(16013/40000)⟩, ⟨areaIndex (0,2,3),false,(196859/250000)⟩,
   ⟨areaIndex (0,1,3),true,(13517/40000)⟩, ⟨areaIndex (1,5,8),true,(22927/125000)⟩, ⟨areaIndex (4,7,9),true,(15309/125000)⟩,
   ⟨areaIndex (4,6,7),true,(34361/250000)⟩, ⟨areaIndex (3,4,6),true,(8573/40000)⟩, ⟨areaIndex (2,5,7),true,(2591/20000)⟩,
   ⟨areaIndex (0,2,9),true,(127629/1000000)⟩, ⟨areaIndex (3,8,9),true,(8813/40000)⟩, ⟨areaIndex (3,7,8),true,(68979/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 61,[233, 18, 249],⟨areaIndex (0,5,8),false,(109669/250000)⟩⟩, .regular ⟨.polynomial 27,[283, 278, 7],⟨areaIndex (0,4,7),true,(80861/250000)⟩⟩,
   .regular ⟨.polynomial 62,[228, 6, 251],⟨areaIndex (1,3,8),false,(142751/200000)⟩⟩, .regular ⟨.polynomial 28,[18, 259, 14],⟨areaIndex (2,3,8),true,(84049/250000)⟩⟩,
   .regular ⟨.polynomial 31,[253, 15, 247],⟨areaIndex (3,5,7),true,(161979/500000)⟩⟩, .regular ⟨.polynomial 32,[254, 15, 246],⟨areaIndex (3,5,9),true,(16253/40000)⟩⟩,
   .support 34 ⟨areaIndex (0,7,8), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [34, 244] ⟨areaIndex (1,7,8),true,(37801/250000)⟩, .support 63 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [34, 234] ⟨areaIndex (1,2,3),true,(122901/1000000)⟩,
   .regular ⟨.polynomial 36,[22],⟨areaIndex (2,4,5),false,(872601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[244, 269, 183, 220, 37, 265, 252],⟨areaIndex (6,7,8),true,(29581/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,2,3, true⟩,[244, 17, 292, 296, 12, 188],⟨areaIndex (2,3,6),false,(297479/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[244, 260, 213, 29, 13, 246],⟨areaIndex (0,2,8),false,(174917/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(174917/250000)⟩, ⟨areaIndex (2,3,6),false,(297479/500000)⟩, ⟨areaIndex (6,7,8),true,(29581/250000)⟩,
   ⟨areaIndex (2,4,5),false,(872601/1000000)⟩, ⟨areaIndex (1,2,3),true,(122901/1000000)⟩, ⟨areaIndex (1,7,8),true,(37801/250000)⟩,
   ⟨areaIndex (3,5,9),true,(16253/40000)⟩, ⟨areaIndex (3,5,7),true,(161979/500000)⟩, ⟨areaIndex (2,3,8),true,(84049/250000)⟩,
   ⟨areaIndex (1,3,8),false,(142751/200000)⟩, ⟨areaIndex (0,4,7),true,(80861/250000)⟩, ⟨areaIndex (0,5,8),false,(109669/250000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,3,7, true⟩,[245, 261, 214, 30, 297, 7],⟨areaIndex (3,7,8),true,(138087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[243, 18, 287, 11, 310, 40, 284],⟨areaIndex (1,2,7),true,(114973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[52, 254, 288, 42, 15, 266, 265],⟨areaIndex (3,4,7),true,(65237/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[241, 10, 51, 283, 7, 279],⟨areaIndex (2,3,7),true,(6587/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[13, 3, 9, 284, 287, 279, 38],⟨areaIndex (2,7,9),true,(2417/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[197, 266, 30, 13, 26, 17, 246],⟨areaIndex (0,8,9),false,(152499/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[7, 266, 275, 2, 42, 270, 263],⟨areaIndex (4,7,8),true,(15927/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[175, 6, 275, 3, 36, 49, 23],⟨areaIndex (1,5,7),true,(66639/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 40, 28, 281, 283, 271, 14],⟨areaIndex (3,7,9),true,(126393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[52, 2, 277, 282, 199, 53],⟨areaIndex (3,4,7),false,(63557/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[47, 265, 9, 271, 25, 317, 34],⟨areaIndex (0,1,8),true,(13777/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[48, 266, 10, 272, 202, 1],⟨areaIndex (3,4,8),false,(50657/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(50657/200000)⟩, ⟨areaIndex (0,1,8),true,(13777/100000)⟩, ⟨areaIndex (3,4,7),false,(63557/250000)⟩,
   ⟨areaIndex (3,7,9),true,(126393/1000000)⟩, ⟨areaIndex (1,5,7),true,(66639/250000)⟩, ⟨areaIndex (4,7,8),true,(15927/125000)⟩,
   ⟨areaIndex (0,8,9),false,(152499/200000)⟩, ⟨areaIndex (2,7,9),true,(2417/20000)⟩, ⟨areaIndex (2,3,7),true,(6587/62500)⟩,
   ⟨areaIndex (3,4,7),true,(65237/500000)⟩, ⟨areaIndex (1,2,7),true,(114973/1000000)⟩, ⟨areaIndex (3,7,8),true,(138087/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[241, 265, 34, 273, 38, 15, 40],⟨areaIndex (2,4,8),false,(321371/500000)⟩⟩, .regular ⟨.polynomial 37,[18, 268],⟨areaIndex (1,3,5),true,(375527/500000)⟩⟩,
   .regular ⟨.polynomial 40,[311, 300, 5],⟨areaIndex (0,3,9),true,(312393/1000000)⟩⟩, .regular ⟨.polynomial 41,[304, 303, 17],⟨areaIndex (0,7,8),true,(76081/250000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 294, 289],⟨areaIndex (1,2,4),true,(300973/1000000)⟩⟩, .regular ⟨.polynomial 43,[297, 295, 14],⟨areaIndex (1,3,4),true,(158237/500000)⟩⟩,
   .regular ⟨.polynomial 64,[256, 298, 10],⟨areaIndex (3,5,7),false,(126123/200000)⟩⟩, .regular ⟨.polynomial 44,[292, 287, 12],⟨areaIndex (2,4,8),true,(39177/125000)⟩⟩,
   .regular ⟨.polynomial 45,[40, 15, 274],⟨areaIndex (2,5,9),true,(1717/5000)⟩⟩, .regular ⟨.polynomial 46,[289, 16, 273],⟨areaIndex (2,8,9),true,(6137/20000)⟩⟩,
   .regular ⟨.polynomial 47,[283, 21, 277],⟨areaIndex (3,5,7),true,(324087/1000000)⟩⟩, .regular ⟨.polynomial 49,[281, 16, 278],⟨areaIndex (4,5,7),true,(39177/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(39177/125000)⟩, ⟨areaIndex (3,5,7),true,(324087/1000000)⟩, ⟨areaIndex (2,8,9),true,(6137/20000)⟩,
   ⟨areaIndex (2,5,9),true,(1717/5000)⟩, ⟨areaIndex (2,4,8),true,(39177/125000)⟩, ⟨areaIndex (3,5,7),false,(126123/200000)⟩,
   ⟨areaIndex (1,3,4),true,(158237/500000)⟩, ⟨areaIndex (1,2,4),true,(300973/1000000)⟩, ⟨areaIndex (0,7,8),true,(76081/250000)⟩,
   ⟨areaIndex (0,3,9),true,(312393/1000000)⟩, ⟨areaIndex (1,3,5),true,(375527/500000)⟩, ⟨areaIndex (2,4,8),false,(321371/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 65,[333, 309, 13, 45, 24],⟨areaIndex (0,1,9),true,(117377/1000000)⟩⟩, .regular ⟨.polynomial 50,[38, 310, 10, 317, 267],⟨areaIndex (0,3,8),true,(34867/100000)⟩⟩,
   .regular ⟨.polynomial 7,[335, 300, 188, 9, 274],⟨areaIndex (1,2,5),true,(214811/1000000)⟩⟩, .regular ⟨.polynomial 10,[53, 6, 302, 301, 219],⟨areaIndex (2,4,9),true,(59697/500000)⟩⟩,
   .regular ⟨.polynomial 12,[32, 5, 308, 304, 266],⟨areaIndex (2,3,7),true,(1647/15625)⟩⟩, .regular ⟨.polynomial 51,[333, 292, 42, 1, 271],⟨areaIndex (2,3,4),true,(127637/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[306, 285, 50, 291, 11],⟨areaIndex (2,5,8),true,(121453/1000000)⟩⟩, .regular ⟨.polynomial 52,[328, 309, 41, 311, 21],⟨areaIndex (0,1,7),true,(7617/50000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 287, 16, 293, 43],⟨areaIndex (3,7,8),true,(27687/200000)⟩⟩, .regular ⟨.polynomial 17,[7, 286, 318, 294, 44],⟨areaIndex (3,8,9),true,(221047/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 12, 319, 317, 269],⟨areaIndex (0,2,9),true,(127799/1000000)⟩⟩, .regular ⟨.polynomial 19,[290, 39, 303, 21, 4, 315, 44],⟨areaIndex (2,5,7),true,(64849/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(64849/500000)⟩, ⟨areaIndex (0,2,9),true,(127799/1000000)⟩, ⟨areaIndex (3,8,9),true,(221047/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(27687/200000)⟩, ⟨areaIndex (0,1,7),true,(7617/50000)⟩, ⟨areaIndex (2,5,8),true,(121453/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(127637/1000000)⟩, ⟨areaIndex (2,3,7),true,(1647/15625)⟩, ⟨areaIndex (2,4,9),true,(59697/500000)⟩,
   ⟨areaIndex (1,2,5),true,(214811/1000000)⟩, ⟨areaIndex (0,3,8),true,(34867/100000)⟩, ⟨areaIndex (0,1,9),true,(117377/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 20,[49, 308, 330, 312, 334, 310, 283],⟨areaIndex (3,4,6),true,(214347/1000000)⟩⟩, .regular ⟨.polynomial 22,[331, 1, 326, 311, 47, 309, 284],⟨areaIndex (4,6,7),true,(27499/200000)⟩⟩,
   .regular ⟨.polynomial 67,[44, 311, 17, 35, 313, 14, 230],⟨areaIndex (4,7,9),true,(61599/500000)⟩⟩, .regular ⟨.polynomial 56,[21, 294, 317, 300, 319, 297, 29],⟨areaIndex (1,5,8),true,(183811/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[8, 337, 320],⟨areaIndex (0,1,3),true,(16917/50000)⟩⟩, .regular ⟨.polynomial 59,[289, 54, 231],⟨areaIndex (0,2,3),false,(196813/250000)⟩⟩,
   .regular ⟨.polynomial 24,[340, 336, 5],⟨areaIndex (0,3,4),true,(400347/1000000)⟩⟩, .regular ⟨.polynomial 60,[0, 285, 273],⟨areaIndex (0,3,9),false,(773047/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[289, 18, 305],⟨areaIndex (0,5,8),false,(438467/1000000)⟩⟩, .regular ⟨.polynomial 27,[339, 334, 7],⟨areaIndex (0,4,7),true,(64699/200000)⟩⟩,
   .regular ⟨.polynomial 62,[284, 6, 307],⟨areaIndex (1,3,8),false,(8917/12500)⟩⟩, .regular ⟨.polynomial 69,[327, 52, 14],⟨areaIndex (1,3,8),true,(382639/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(382639/1000000)⟩, ⟨areaIndex (1,3,8),false,(8917/12500)⟩, ⟨areaIndex (0,4,7),true,(64699/200000)⟩,
   ⟨areaIndex (0,5,8),false,(438467/1000000)⟩, ⟨areaIndex (0,3,9),false,(773047/1000000)⟩, ⟨areaIndex (0,3,4),true,(400347/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(196813/250000)⟩, ⟨areaIndex (0,1,3),true,(16917/50000)⟩, ⟨areaIndex (1,5,8),true,(183811/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(61599/500000)⟩, ⟨areaIndex (4,6,7),true,(27499/200000)⟩, ⟨areaIndex (3,4,6),true,(214347/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 28,[19, 316, 15],⟨areaIndex (2,3,8),true,(336843/1000000)⟩⟩, .regular ⟨.polynomial 31,[310, 16, 304],⟨areaIndex (3,5,7),true,(64887/200000)⟩⟩,
   .regular ⟨.polynomial 32,[311, 16, 303],⟨areaIndex (3,5,9),true,(407047/1000000)⟩⟩, .support 34 ⟨areaIndex (0,7,8), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [35, 301] ⟨areaIndex (1,7,8),true,(151223/1000000)⟩,
   .support 63 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [35, 291] ⟨areaIndex (1,2,3),true,(122911/1000000)⟩, .regular ⟨.polynomial 36,[23],⟨areaIndex (2,4,5),false,(872363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[301, 326, 240, 277, 38, 322, 309],⟨areaIndex (6,7,8),true,(118329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 6,2,3, true⟩,[301, 18, 349, 353, 13, 245],⟨areaIndex (2,3,6),false,(59483/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[301, 317, 270, 30, 14, 303],⟨areaIndex (0,2,8),false,(699573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[299, 18, 343, 11, 366, 40, 340],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[52, 310, 344, 42, 15, 322, 321],⟨areaIndex (3,4,7),true,(65243/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[297, 9, 51, 339, 6, 335],⟨areaIndex (2,3,7),true,(21091/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(21091/200000)⟩, ⟨areaIndex (3,4,7),true,(65243/500000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩,
   ⟨areaIndex (0,2,8),false,(699573/1000000)⟩, ⟨areaIndex (2,3,6),false,(59483/100000)⟩, ⟨areaIndex (6,7,8),true,(118329/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(872363/1000000)⟩, ⟨areaIndex (1,2,3),true,(122911/1000000)⟩, ⟨areaIndex (1,7,8),true,(151223/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(407047/1000000)⟩, ⟨areaIndex (3,5,7),true,(64887/200000)⟩, ⟨areaIndex (2,3,8),true,(336843/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,0,3, true⟩,[298, 321, 20, 12, 19, 305],⟨areaIndex (0,3,8),false,(602309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[14, 28, 9, 341, 344, 336, 39],⟨areaIndex (2,7,9),true,(120879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[254, 323, 31, 13, 27, 18, 303],⟨areaIndex (0,8,9),false,(47653/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[7, 323, 332, 3, 43, 327, 320],⟨areaIndex (4,7,8),true,(127461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[232, 31, 332, 4, 37, 50, 24],⟨areaIndex (1,5,7),true,(133429/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 41, 29, 338, 340, 328, 14],⟨areaIndex (3,7,9),true,(126479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[53, 2, 334, 339, 256, 54],⟨areaIndex (3,4,7),false,(254097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[48, 322, 34, 328, 26, 374, 35],⟨areaIndex (0,1,8),true,(34483/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[49, 323, 35, 329, 259, 1],⟨areaIndex (3,4,8),false,(253219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[298, 322, 35, 330, 39, 15, 41],⟨areaIndex (2,4,8),false,(642477/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[18, 325],⟨areaIndex (1,3,5),true,(751073/1000000)⟩⟩, .regular ⟨.polynomial 40,[368, 357, 5],⟨areaIndex (0,3,9),true,(312479/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(312479/1000000)⟩, ⟨areaIndex (1,3,5),true,(751073/1000000)⟩, ⟨areaIndex (2,4,8),false,(642477/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(253219/1000000)⟩, ⟨areaIndex (0,1,8),true,(34483/250000)⟩, ⟨areaIndex (3,4,7),false,(254097/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(126479/1000000)⟩, ⟨areaIndex (1,5,7),true,(133429/500000)⟩, ⟨areaIndex (4,7,8),true,(127461/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(47653/62500)⟩, ⟨areaIndex (2,7,9),true,(120879/1000000)⟩, ⟨areaIndex (0,3,8),false,(602309/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 41,[361, 360, 17],⟨areaIndex (0,7,8),true,(304329/1000000)⟩⟩, .regular ⟨.polynomial 42,[15, 351, 346],⟨areaIndex (1,2,4),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 43,[354, 352, 15],⟨areaIndex (1,3,4),true,(158243/500000)⟩⟩, .regular ⟨.polynomial 64,[313, 355, 10],⟨areaIndex (3,5,7),false,(630313/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[349, 344, 12],⟨areaIndex (2,4,8),true,(313461/1000000)⟩⟩, .regular ⟨.polynomial 45,[41, 15, 331],⟨areaIndex (2,5,9),true,(343577/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[346, 16, 330],⟨areaIndex (2,8,9),true,(306879/1000000)⟩⟩, .regular ⟨.polynomial 65,[388, 364, 11, 44, 22],⟨areaIndex (0,1,9),true,(7341/62500)⟩⟩,
   .regular ⟨.polynomial 50,[37, 365, 8, 372, 322],⟨areaIndex (0,3,8),true,(348697/1000000)⟩⟩, .regular ⟨.polynomial 7,[390, 355, 243, 7, 329],⟨areaIndex (1,2,5),true,(53703/250000)⟩⟩,
   .regular ⟨.polynomial 10,[52, 4, 357, 356, 274],⟨areaIndex (2,4,9),true,(119509/1000000)⟩⟩, .regular ⟨.polynomial 51,[387, 346, 40, 0, 325],⟨areaIndex (2,3,4),true,(31923/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(31923/250000)⟩, ⟨areaIndex (2,4,9),true,(119509/1000000)⟩, ⟨areaIndex (1,2,5),true,(53703/250000)⟩,
   ⟨areaIndex (0,3,8),true,(348697/1000000)⟩, ⟨areaIndex (0,1,9),true,(7341/62500)⟩, ⟨areaIndex (2,8,9),true,(306879/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(343577/1000000)⟩, ⟨areaIndex (2,4,8),true,(313461/1000000)⟩, ⟨areaIndex (3,5,7),false,(630313/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(158243/500000)⟩, ⟨areaIndex (1,2,4),true,(12039/40000)⟩, ⟨areaIndex (0,7,8),true,(304329/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 68,[360, 339, 48, 345, 8],⟨areaIndex (2,5,8),true,(121533/1000000)⟩⟩, .regular ⟨.polynomial 52,[382, 363, 39, 365, 18],⟨areaIndex (0,1,7),true,(152437/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 341, 13, 347, 41],⟨areaIndex (3,7,8),true,(34627/250000)⟩⟩, .regular ⟨.polynomial 17,[6, 340, 372, 348, 42],⟨areaIndex (3,8,9),true,(110579/500000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 9, 373, 371, 323],⟨areaIndex (0,2,9),true,(25567/200000)⟩⟩, .regular ⟨.polynomial 19,[344, 36, 357, 18, 4, 369, 42],⟨areaIndex (2,5,7),true,(16223/125000)⟩⟩,
   .regular ⟨.polynomial 20,[47, 362, 384, 366, 388, 364, 337],⟨areaIndex (3,4,6),true,(4287/20000)⟩⟩, .regular ⟨.polynomial 22,[385, 1, 380, 365, 45, 363, 338],⟨areaIndex (4,6,7),true,(17189/125000)⟩⟩,
   .regular ⟨.polynomial 56,[17, 347, 370, 353, 372, 350, 25],⟨areaIndex (1,5,8),true,(18391/100000)⟩⟩, .regular ⟨.polynomial 58,[7, 390, 373],⟨areaIndex (0,1,3),true,(338437/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[342, 51, 284],⟨areaIndex (0,2,3),false,(78723/100000)⟩⟩, .regular ⟨.polynomial 24,[393, 389, 4],⟨areaIndex (0,3,4),true,(8007/20000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(8007/20000)⟩, ⟨areaIndex (0,2,3),false,(78723/100000)⟩, ⟨areaIndex (0,1,3),true,(338437/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(18391/100000)⟩, ⟨areaIndex (4,6,7),true,(17189/125000)⟩, ⟨areaIndex (3,4,6),true,(4287/20000)⟩,
   ⟨areaIndex (2,5,7),true,(16223/125000)⟩, ⟨areaIndex (0,2,9),true,(25567/200000)⟩, ⟨areaIndex (3,8,9),true,(110579/500000)⟩,
   ⟨areaIndex (3,7,8),true,(34627/250000)⟩, ⟨areaIndex (0,1,7),true,(152437/1000000)⟩, ⟨areaIndex (2,5,8),true,(121533/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 60,[0, 338, 326],⟨areaIndex (0,3,9),false,(193261/250000)⟩⟩, .regular ⟨.polynomial 61,[342, 16, 358],⟨areaIndex (0,5,8),false,(10961/25000)⟩⟩,
   .regular ⟨.polynomial 70,[37, 383, 10],⟨areaIndex (0,3,9),true,(312849/1000000)⟩⟩, .regular ⟨.polynomial 27,[393, 388, 7],⟨areaIndex (0,4,7),true,(40439/125000)⟩⟩,
   .regular ⟨.polynomial 62,[338, 7, 361],⟨areaIndex (1,3,8),false,(713261/1000000)⟩⟩, .regular ⟨.polynomial 69,[381, 49, 14],⟨areaIndex (1,3,8),true,(382731/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[363, 15, 357],⟨areaIndex (3,5,7),true,(81127/250000)⟩⟩, .support 34 ⟨areaIndex (0,7,8), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [30, 353] ⟨areaIndex (1,7,8),true,(6049/40000)⟩,
   .support 63 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [30, 343] ⟨areaIndex (1,2,3),true,(3841/31250)⟩, .regular ⟨.polynomial 36,[21],⟨areaIndex (2,4,5),false,(218077/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,2,3, true⟩,[352, 15, 400, 404, 11, 296],⟨areaIndex (2,3,6),false,(297407/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[352, 368, 321, 26, 12, 354],⟨areaIndex (0,2,8),false,(349781/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(349781/500000)⟩, ⟨areaIndex (2,3,6),false,(297407/500000)⟩, ⟨areaIndex (2,4,5),false,(218077/250000)⟩,
   ⟨areaIndex (1,2,3),true,(3841/31250)⟩, ⟨areaIndex (1,7,8),true,(6049/40000)⟩, ⟨areaIndex (3,5,7),true,(81127/250000)⟩,
   ⟨areaIndex (1,3,8),true,(382731/1000000)⟩, ⟨areaIndex (1,3,8),false,(713261/1000000)⟩, ⟨areaIndex (0,4,7),true,(40439/125000)⟩,
   ⟨areaIndex (0,3,9),true,(312849/1000000)⟩, ⟨areaIndex (0,5,8),false,(10961/25000)⟩, ⟨areaIndex (0,3,9),false,(193261/250000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[45, 360, 394, 35, 12, 372, 371],⟨areaIndex (3,4,7),true,(130489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[347, 6, 44, 389, 4, 385],⟨areaIndex (2,3,7),true,(13183/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,0,3, true⟩,[348, 371, 17, 8, 16, 355],⟨areaIndex (0,3,8),false,(150553/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[10, 24, 7, 391, 394, 386, 32],⟨areaIndex (2,7,9),true,(120887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[5, 372, 381, 2, 35, 376, 369],⟨areaIndex (4,7,8),true,(127469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[281, 26, 381, 3, 31, 42, 20],⟨areaIndex (1,5,7),true,(26693/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[44, 1, 382, 387, 304, 45],⟨areaIndex (3,4,7),false,(127033/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[39, 370, 28, 376, 21, 422, 29],⟨areaIndex (0,1,8),true,(68991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[40, 371, 29, 377, 307, 1],⟨areaIndex (3,4,8),false,(253189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[346, 370, 29, 378, 33, 11, 34],⟨areaIndex (2,4,8),false,(128483/200000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 373],⟨areaIndex (1,3,5),true,(30043/40000)⟩⟩, .regular ⟨.polynomial 43,[399, 397, 10],⟨areaIndex (1,3,4),true,(316489/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(316489/1000000)⟩, ⟨areaIndex (1,3,5),true,(30043/40000)⟩, ⟨areaIndex (2,4,8),false,(128483/200000)⟩,
   ⟨areaIndex (3,4,8),false,(253189/1000000)⟩, ⟨areaIndex (0,1,8),true,(68991/500000)⟩, ⟨areaIndex (3,4,7),false,(127033/500000)⟩,
   ⟨areaIndex (1,5,7),true,(26693/100000)⟩, ⟨areaIndex (4,7,8),true,(127469/1000000)⟩, ⟨areaIndex (2,7,9),true,(120887/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(150553/250000)⟩, ⟨areaIndex (2,3,7),true,(13183/125000)⟩, ⟨areaIndex (3,4,7),true,(130489/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 64,[358, 400, 6],⟨areaIndex (3,5,7),false,(630241/1000000)⟩⟩, .regular ⟨.polynomial 44,[394, 389, 8],⟨areaIndex (2,4,8),true,(313469/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[32, 10, 376],⟨areaIndex (2,5,9),true,(343671/1000000)⟩⟩, .regular ⟨.polynomial 46,[391, 11, 375],⟨areaIndex (2,8,9),true,(306887/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[433, 409, 8, 35, 16],⟨areaIndex (0,1,9),true,(58737/500000)⟩⟩, .regular ⟨.polynomial 50,[29, 410, 26, 417, 367],⟨areaIndex (0,3,8),true,(174369/500000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 3, 401, 400, 318],⟨areaIndex (2,4,9),true,(119543/1000000)⟩⟩, .regular ⟨.polynomial 51,[431, 390, 31, 0, 369],⟨areaIndex (2,3,4),true,(31927/250000)⟩⟩,
   .regular ⟨.polynomial 68,[404, 383, 38, 389, 7],⟨areaIndex (2,5,8),true,(121559/1000000)⟩⟩, .regular ⟨.polynomial 52,[426, 407, 29, 409, 14],⟨areaIndex (0,1,7),true,(76231/500000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 385, 57, 391, 32],⟨areaIndex (3,7,8),true,(5541/40000)⟩⟩, .regular ⟨.polynomial 17,[5, 384, 416, 392, 33],⟨areaIndex (3,8,9),true,(221181/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(221181/1000000)⟩, ⟨areaIndex (3,7,8),true,(5541/40000)⟩, ⟨areaIndex (0,1,7),true,(76231/500000)⟩,
   ⟨areaIndex (2,5,8),true,(121559/1000000)⟩, ⟨areaIndex (2,3,4),true,(31927/250000)⟩, ⟨areaIndex (2,4,9),true,(119543/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(174369/500000)⟩, ⟨areaIndex (0,1,9),true,(58737/500000)⟩, ⟨areaIndex (2,8,9),true,(306887/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(343671/1000000)⟩, ⟨areaIndex (2,4,8),true,(313469/1000000)⟩, ⟨areaIndex (3,5,7),false,(630241/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 18,[7, 8, 417, 415, 367],⟨areaIndex (0,2,9),true,(127843/1000000)⟩⟩, .regular ⟨.polynomial 19,[388, 28, 401, 14, 4, 413, 32],⟨areaIndex (2,5,7),true,(64903/500000)⟩⟩,
   .regular ⟨.polynomial 21,[432, 5, 422, 410, 8, 406, 381],⟨areaIndex (3,6,8),true,(4361/31250)⟩⟩, .regular ⟨.polynomial 22,[429, 1, 424, 409, 35, 407, 382],⟨areaIndex (4,6,7),true,(34379/250000)⟩⟩,
   .regular ⟨.polynomial 56,[16, 391, 414, 397, 416, 394, 21],⟨areaIndex (1,5,8),true,(91967/500000)⟩⟩, .regular ⟨.polynomial 58,[7, 434, 417],⟨areaIndex (0,1,3),true,(169231/500000)⟩⟩,
   .regular ⟨.polynomial 59,[386, 42, 328],⟨areaIndex (0,2,3),false,(787227/1000000)⟩⟩, .regular ⟨.polynomial 61,[384, 13, 400],⟨areaIndex (0,5,8),false,(438399/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[29, 425, 8],⟨areaIndex (0,3,9),true,(312969/1000000)⟩⟩, .regular ⟨.polynomial 27,[435, 430, 5],⟨areaIndex (0,4,7),true,(80879/250000)⟩⟩,
   .regular ⟨.polynomial 62,[380, 5, 403],⟨areaIndex (1,3,8),false,(713237/1000000)⟩⟩, .regular ⟨.polynomial 69,[423, 39, 12],⟨areaIndex (1,3,8),true,(1531/4000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(1531/4000)⟩, ⟨areaIndex (1,3,8),false,(713237/1000000)⟩, ⟨areaIndex (0,4,7),true,(80879/250000)⟩,
   ⟨areaIndex (0,3,9),true,(312969/1000000)⟩, ⟨areaIndex (0,5,8),false,(438399/1000000)⟩, ⟨areaIndex (0,2,3),false,(787227/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(169231/500000)⟩, ⟨areaIndex (1,5,8),true,(91967/500000)⟩, ⟨areaIndex (4,6,7),true,(34379/250000)⟩,
   ⟨areaIndex (3,6,8),true,(4361/31250)⟩, ⟨areaIndex (2,5,7),true,(64903/500000)⟩, ⟨areaIndex (0,2,9),true,(127843/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 28,[34, 412, 13],⟨areaIndex (2,3,8),true,(336989/1000000)⟩⟩, .regular ⟨.polynomial 71,[406, 10, 401],⟨areaIndex (3,5,6),true,(20347/62500)⟩⟩,
   .regular ⟨.polynomial 31,[407, 15, 401],⟨areaIndex (3,5,7),true,(12981/40000)⟩⟩, .regular ⟨.polynomial 36,[19],⟨areaIndex (2,4,5),false,(218073/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,2,3, true⟩,[394, 57, 442, 446, 9, 338],⟨areaIndex (2,3,6),false,(148703/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[387, 2, 35, 429, 44, 425],⟨areaIndex (2,3,7),true,(52733/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,0,3, true⟩,[388, 411, 13, 6, 12, 395],⟨areaIndex (0,3,8),false,(602189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[343, 412, 22, 6, 18, 54, 392],⟨areaIndex (0,8,9),false,(76243/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[3, 412, 421, 2, 30, 416, 409],⟨areaIndex (4,7,8),true,(12747/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[321, 22, 421, 3, 71, 34, 16],⟨areaIndex (1,5,7),true,(266947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[322, 23, 422, 4, 426, 8, 410],⟨areaIndex (5,6,7),true,(24897/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[37, 2, 423, 428, 345, 38],⟨areaIndex (3,4,7),false,(254057/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(254057/1000000)⟩, ⟨areaIndex (5,6,7),true,(24897/200000)⟩, ⟨areaIndex (1,5,7),true,(266947/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(12747/100000)⟩, ⟨areaIndex (0,8,9),false,(76243/100000)⟩, ⟨areaIndex (0,3,8),false,(602189/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(52733/500000)⟩, ⟨areaIndex (2,3,6),false,(148703/250000)⟩, ⟨areaIndex (2,4,5),false,(218073/250000)⟩,
   ⟨areaIndex (3,5,7),true,(12981/40000)⟩, ⟨areaIndex (3,5,6),true,(20347/62500)⟩, ⟨areaIndex (2,3,8),true,(336989/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[35, 411, 25, 417, 347, 0],⟨areaIndex (3,4,8),false,(126591/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[386, 410, 25, 418, 29, 9, 30],⟨areaIndex (2,4,8),false,(642397/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[344, 447, 3],⟨areaIndex (0,5,7),true,(93819/250000)⟩⟩, .regular ⟨.polynomial 64,[397, 439, 5],⟨areaIndex (3,5,7),false,(39389/62500)⟩⟩,
   .regular ⟨.polynomial 44,[433, 428, 7],⟨areaIndex (2,4,8),true,(31347/100000)⟩⟩, .regular ⟨.polynomial 49,[419, 8, 416],⟨areaIndex (4,5,7),true,(31347/100000)⟩⟩,
   .regular ⟨.polynomial 50,[66, 447, 21, 454, 404],⟨areaIndex (0,3,8),true,(348751/1000000)⟩⟩, .regular ⟨.polynomial 68,[439, 418, 29, 424, 3],⟨areaIndex (2,5,8),true,(60783/500000)⟩⟩,
   .regular ⟨.polynomial 52,[461, 442, 22, 444, 8],⟨areaIndex (0,1,7),true,(152469/1000000)⟩⟩, .regular ⟨.polynomial 16,[2, 420, 92, 426, 25],⟨areaIndex (3,7,8),true,(138541/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 419, 451, 427, 26],⟨areaIndex (3,8,9),true,(55301/250000)⟩⟩, .regular ⟨.polynomial 19,[422, 62, 435, 48, 3, 447, 24],⟨areaIndex (2,5,7),true,(129811/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(129811/1000000)⟩, ⟨areaIndex (3,8,9),true,(55301/250000)⟩, ⟨areaIndex (3,7,8),true,(138541/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(152469/1000000)⟩, ⟨areaIndex (2,5,8),true,(60783/500000)⟩, ⟨areaIndex (0,3,8),true,(348751/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(31347/100000)⟩, ⟨areaIndex (2,4,8),true,(31347/100000)⟩, ⟨areaIndex (3,5,7),false,(39389/62500)⟩,
   ⟨areaIndex (0,5,7),true,(93819/250000)⟩, ⟨areaIndex (2,4,8),false,(642397/1000000)⟩, ⟨areaIndex (3,4,8),false,(126591/500000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 22,[462, 0, 457, 442, 26, 440, 415],⟨areaIndex (4,6,7),true,(68759/500000)⟩⟩, .regular ⟨.polynomial 56,[49, 424, 447, 430, 449, 427, 13],⟨areaIndex (1,5,8),true,(9197/50000)⟩⟩,
   .regular ⟨.polynomial 58,[5, 467, 450],⟨areaIndex (0,1,3),true,(338469/1000000)⟩⟩, .regular ⟨.polynomial 61,[416, 8, 432],⟨areaIndex (0,5,8),false,(219193/500000)⟩⟩,
   .regular ⟨.polynomial 70,[21, 457, 5],⟨areaIndex (0,3,9),true,(62603/200000)⟩⟩, .regular ⟨.polynomial 27,[467, 462, 4],⟨areaIndex (0,4,7),true,(161759/500000)⟩⟩,
   .regular ⟨.polynomial 69,[454, 70, 8],⟨areaIndex (1,3,8),true,(191383/500000)⟩⟩, .regular ⟨.polynomial 29,[448, 444, 6],⟨areaIndex (2,4,6),true,(161759/500000)⟩⟩,
   .regular ⟨.polynomial 31,[437, 10, 431],⟨areaIndex (3,5,7),true,(324541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[25, 429, 463, 104, 81, 441, 440],⟨areaIndex (3,4,7),true,(13049/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[416, 1, 24, 458, 73, 454],⟨areaIndex (2,3,7),true,(26367/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,3, true⟩,[417, 440, 9, 4, 8, 424],⟨areaIndex (0,3,8),false,(602183/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(602183/1000000)⟩, ⟨areaIndex (2,3,7),true,(26367/250000)⟩, ⟨areaIndex (3,4,7),true,(13049/100000)⟩,
   ⟨areaIndex (3,5,7),true,(324541/1000000)⟩, ⟨areaIndex (2,4,6),true,(161759/500000)⟩, ⟨areaIndex (1,3,8),true,(191383/500000)⟩,
   ⟨areaIndex (0,4,7),true,(161759/500000)⟩, ⟨areaIndex (0,3,9),true,(62603/200000)⟩, ⟨areaIndex (0,5,8),false,(219193/500000)⟩,
   ⟨areaIndex (0,1,3),true,(338469/1000000)⟩, ⟨areaIndex (1,5,8),true,(9197/50000)⟩, ⟨areaIndex (4,6,7),true,(68759/500000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[348, 14, 448, 1, 98, 61, 10],⟨areaIndex (1,5,7),true,(266951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[23, 28, 449, 454, 371, 24],⟨areaIndex (3,4,7),false,(127027/500000)⟩⟩,
   .regular ⟨.polynomial 43,[462, 460, 4],⟨areaIndex (1,3,4),true,(31649/100000)⟩⟩, .regular ⟨.polynomial 64,[421, 463, 2],⟨areaIndex (3,5,7),false,(31511/50000)⟩⟩,
   .regular ⟨.polynomial 50,[88, 469, 11, 476, 426],⟨areaIndex (0,3,8),true,(87189/250000)⟩⟩, .regular ⟨.polynomial 68,[461, 440, 17, 446, 1],⟨areaIndex (2,5,8),true,(121567/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[483, 464, 12, 466, 4],⟨areaIndex (0,1,7),true,(19059/125000)⟩⟩, .regular ⟨.polynomial 17,[2, 440, 472, 448, 15],⟨areaIndex (3,8,9),true,(55303/250000)⟩⟩,
   .regular ⟨.polynomial 21,[486, 2, 476, 464, 3, 460, 435],⟨areaIndex (3,6,8),true,(27911/200000)⟩⟩, .regular ⟨.polynomial 56,[6, 444, 467, 450, 469, 447, 7],⟨areaIndex (1,5,8),true,(183943/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[3, 487, 470],⟨areaIndex (0,1,3),true,(42309/125000)⟩⟩, .regular ⟨.polynomial 61,[436, 6, 452],⟨areaIndex (0,5,8),false,(438381/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(438381/1000000)⟩, ⟨areaIndex (0,1,3),true,(42309/125000)⟩, ⟨areaIndex (1,5,8),true,(183943/1000000)⟩,
   ⟨areaIndex (3,6,8),true,(27911/200000)⟩, ⟨areaIndex (3,8,9),true,(55303/250000)⟩, ⟨areaIndex (0,1,7),true,(19059/125000)⟩,
   ⟨areaIndex (2,5,8),true,(121567/1000000)⟩, ⟨areaIndex (0,3,8),true,(87189/250000)⟩, ⟨areaIndex (3,5,7),false,(31511/50000)⟩,
   ⟨areaIndex (1,3,4),true,(31649/100000)⟩, ⟨areaIndex (3,4,7),false,(127027/500000)⟩, ⟨areaIndex (1,5,7),true,(266951/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 70,[12, 477, 4],⟨areaIndex (0,3,9),true,(313029/1000000)⟩⟩, .regular ⟨.polynomial 71,[454, 4, 449],⟨areaIndex (3,5,6),true,(65111/200000)⟩⟩,
   .regular ⟨.polynomial 50,[98, 479, 1, 486, 436],⟨areaIndex (0,3,8),true,(348757/1000000)⟩⟩, .regular ⟨.polynomial 16,[0, 450, 122, 456, 3],⟨areaIndex (3,7,8),true,(34637/250000)⟩⟩,
   .regular ⟨.polynomial 31,[457, 0, 451],⟨areaIndex (3,5,7),true,(81137/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(81137/250000)⟩, ⟨areaIndex (3,7,8),true,(34637/250000)⟩, ⟨areaIndex (0,3,8),true,(348757/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(65111/200000)⟩, ⟨areaIndex (0,3,9),true,(313029/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(42309/125000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(8007/20000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(348757/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(157791/1000000)⟩, ⟨areaIndex (0,5,7),true,(93819/250000)⟩,
   ⟨areaIndex (0,5,8),true,(160201/1000000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,7,8),true,(304329/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(183943/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,4,6),true,(161759/500000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(31347/100000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (3,5,6),true,(65111/200000)⟩,
   ⟨areaIndex (3,5,7),true,(81137/250000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(279/1000)⟩,
   ⟨areaIndex (4,5,7),true,(31347/100000)⟩]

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
  have hsub : exported.all (state35.contains) = true := by decide +kernel
  intro e he
  exact hb36 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmlpmStage0
