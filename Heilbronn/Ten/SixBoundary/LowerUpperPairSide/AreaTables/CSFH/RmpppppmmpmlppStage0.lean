module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpppppmmpmLpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmlppStage0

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
   Bracket.fact (5,8,9) false, Bracket.fact (1,3,6) true, Bracket.fact (0,4,6) true,
   Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false, Bracket.fact (0,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (1,4,6) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false, Bracket.fact (0,6,7) false,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(398975719/500000000)⟩, ⟨areaIndex (3,5,9),false,(805760901/1000000000)⟩, ⟨areaIndex (2,8,9),false,(284170806093/500000000000)⟩,
   ⟨areaIndex (2,5,9),false,(706727430727/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(939447793/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(348901/1000000)⟩, ⟨areaIndex (1,8,9),false,(196712107629/250000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(75554363619/100000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(6052272449/10000000000)⟩,
   ⟨areaIndex (0,8,9),false,(77021/100000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(306540465981/500000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(835827777/1000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(164172223/1000000000)⟩, ⟨areaIndex (0,2,5),true,(330669091437/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(651099/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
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
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (284170806093/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (164172223/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (330669091437/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (651099/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 3 2 5 7 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 7 0 3 4 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 3 5 8 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 7 0 1 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 7 0 5 8 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 4 7 0 1 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 4 8 0 3 5 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 5 9 0 3 4 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 8 0 2 4 5

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 9 0 3 4 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (2,3,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (2,5,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,5,8,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def terms22 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,1,3) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,2,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,3,4) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,4,8) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,5,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (2,8,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (3,5,7) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (3,5,9) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (4,5,7) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 1 7 0 2 4 5

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 1 7 2 3 5 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 2 5 0 1 3 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 5 8 1 3 4 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 7 8 1 2 4 5

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (0,1,3,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,2,3,5)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,2,5,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (0,3,4,5)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (1,3,5,7)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (1,3,5,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,1,4,5)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (4,5,7,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[71, 62, 70, 66, 17],⟨areaIndex (0,1,4),true,(118671/500000)⟩⟩, .regular ⟨.polynomial 1,[73, 46, 68, 57, 20],⟨areaIndex (1,2,5),true,(177861/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[0, 48, 56, 49, 5],⟨areaIndex (1,2,3),true,(11473/100000)⟩⟩, .regular ⟨.polynomial 3,[51, 44, 49, 48, 8],⟨areaIndex (2,4,9),true,(103871/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 38, 57, 50, 10],⟨areaIndex (1,3,9),true,(104949/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 38, 56, 52, 15],⟨areaIndex (2,3,7),true,(9751/100000)⟩⟩,
   .regular ⟨.polynomial 6,[5, 43, 68, 59, 14],⟨areaIndex (0,3,4),true,(244673/1000000)⟩⟩, .regular ⟨.polynomial 7,[69, 29, 65, 34, 7],⟨areaIndex (0,5,8),true,(161769/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[53, 30, 49, 35, 8],⟨areaIndex (2,5,8),true,(113401/1000000)⟩⟩, .regular ⟨.polynomial 9,[33, 6, 49, 61, 0, 60, 18],⟨areaIndex (2,5,7),true,(22701/200000)⟩⟩,
   .regular ⟨.polynomial 10,[47, 79, 72, 61, 75, 60, 28],⟨areaIndex (1,5,7),true,(224657/1000000)⟩⟩, .regular ⟨.polynomial 11,[43, 7, 33, 59, 42, 54, 15],⟨areaIndex (3,8,9),true,(111747/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(111747/1000000)⟩, ⟨areaIndex (1,5,7),true,(224657/1000000)⟩, ⟨areaIndex (2,5,7),true,(22701/200000)⟩,
   ⟨areaIndex (2,5,8),true,(113401/1000000)⟩, ⟨areaIndex (0,5,8),true,(161769/1000000)⟩, ⟨areaIndex (0,3,4),true,(244673/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(9751/100000)⟩, ⟨areaIndex (1,3,9),true,(104949/1000000)⟩, ⟨areaIndex (2,4,9),true,(103871/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(11473/100000)⟩, ⟨areaIndex (1,2,5),true,(177861/1000000)⟩, ⟨areaIndex (0,1,4),true,(118671/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[11, 2, 74, 67, 82, 56, 20],⟨areaIndex (0,2,7),true,(113581/1000000)⟩⟩, .regular ⟨.polynomial 13,[5, 52, 35, 0, 71, 53, 25],⟨areaIndex (2,5,7),true,(23409/200000)⟩⟩,
   .regular ⟨.polynomial 14,[85, 42, 79, 64, 84, 50, 24],⟨areaIndex (0,4,7),true,(152531/1000000)⟩⟩, .regular ⟨.polynomial 15,[46, 75, 73, 50, 78, 42, 32],⟨areaIndex (4,8,9),true,(132293/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 38, 51, 74, 76, 47, 16],⟨areaIndex (0,3,8),true,(141917/1000000)⟩⟩, .regular ⟨.polynomial 17,[85, 41, 79, 57, 84, 43, 21],⟨areaIndex (0,7,8),true,(176781/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 41, 55, 75, 80, 47, 35],⟨areaIndex (4,7,9),true,(27253/250000)⟩⟩, .regular ⟨.polynomial 19,[13, 59, 49],⟨areaIndex (2,3,8),true,(28351/100000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 59, 43],⟨areaIndex (2,5,9),true,(60609/200000)⟩⟩, .regular ⟨.polynomial 21,[53, 9, 43],⟨areaIndex (3,5,9),true,(297747/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[84],⟨areaIndex (0,2,5),true,(347/500)⟩⟩, .regular ⟨.polynomial 23,[60],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(347/500)⟩, ⟨areaIndex (3,5,9),true,(297747/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(60609/200000)⟩, ⟨areaIndex (2,3,8),true,(28351/100000)⟩, ⟨areaIndex (4,7,9),true,(27253/250000)⟩,
   ⟨areaIndex (0,7,8),true,(176781/1000000)⟩, ⟨areaIndex (0,3,8),true,(141917/1000000)⟩, ⟨areaIndex (4,8,9),true,(132293/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(152531/1000000)⟩, ⟨areaIndex (2,5,7),true,(23409/200000)⟩, ⟨areaIndex (0,2,7),true,(113581/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[71],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 24,[70],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[46, 20, 90, 13, 86, 69, 61],⟨areaIndex (4,7,8),true,(22739/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, true⟩,[44, 59, 19, 10, 43, 40],⟨areaIndex (0,8,9),false,(192511/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[43, 55, 20, 88, 97, 78, 17],⟨areaIndex (1,7,8),true,(5439/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[44, 56, 21, 89, 93, 65, 62],⟨areaIndex (3,7,8),true,(115293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[44, 11, 87, 15, 102, 86, 84],⟨areaIndex (1,2,7),true,(112653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[3, 52, 88, 13, 24, 66, 65],⟨areaIndex (3,4,7),true,(111317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,4,5, true⟩,[43, 0, 82, 83, 40, 7],⟨areaIndex (4,5,7),false,(657669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[42, 3, 4, 84, 87, 79, 71],⟨areaIndex (2,7,9),true,(57947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[41, 55, 83, 5, 87, 69, 68],⟨areaIndex (3,4,7),true,(114983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[11, 67, 26, 15, 107, 106, 105],⟨areaIndex (0,1,8),true,(23251/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(23251/200000)⟩, ⟨areaIndex (3,4,7),true,(114983/1000000)⟩, ⟨areaIndex (2,7,9),true,(57947/500000)⟩,
   ⟨areaIndex (4,5,7),false,(657669/1000000)⟩, ⟨areaIndex (3,4,7),true,(111317/1000000)⟩, ⟨areaIndex (1,2,7),true,(112653/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(115293/1000000)⟩, ⟨areaIndex (1,7,8),true,(5439/50000)⟩, ⟨areaIndex (0,8,9),false,(192511/250000)⟩,
   ⟨areaIndex (4,7,8),true,(22739/200000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[12, 68, 27, 16, 12],⟨areaIndex (2,3,8),false,(700599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[13, 69, 28, 17, 85, 41],⟨areaIndex (2,4,8),false,(166539/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[1, 8, 78, 32, 110, 109, 2],⟨areaIndex (0,1,7),true,(60463/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[43, 67, 25, 83, 107, 16],⟨areaIndex (0,2,7),true,(19957/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[44, 67, 31, 83, 17, 102],⟨areaIndex (0,5,8),true,(40621/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[45, 68, 32, 84, 15, 16],⟨areaIndex (3,4,8),false,(133319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[46, 69, 33, 85, 88, 76, 20],⟨areaIndex (3,8,9),true,(157797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[5, 16, 83, 87, 17, 1],⟨areaIndex (3,4,7),false,(128893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[46, 65, 10, 84, 21, 3, 102],⟨areaIndex (0,5,7),true,(21027/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[46, 67, 2, 77, 61, 58],⟨areaIndex (0,8,9),false,(767819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[47, 68, 3, 78, 56, 41],⟨areaIndex (1,3,8),false,(749489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[14, 71, 20, 74, 22, 3],⟨areaIndex (3,4,8),false,(31989/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(31989/125000)⟩, ⟨areaIndex (1,3,8),false,(749489/1000000)⟩, ⟨areaIndex (0,8,9),false,(767819/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(21027/62500)⟩, ⟨areaIndex (3,4,7),false,(128893/500000)⟩, ⟨areaIndex (3,8,9),true,(157797/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(133319/500000)⟩, ⟨areaIndex (0,5,8),true,(40621/250000)⟩, ⟨areaIndex (0,2,7),true,(19957/125000)⟩,
   ⟨areaIndex (0,1,7),true,(60463/500000)⟩, ⟨areaIndex (2,4,8),false,(166539/250000)⟩, ⟨areaIndex (2,3,8),false,(700599/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[48, 70, 32, 75, 93, 27],⟨areaIndex (2,5,8),true,(29051/250000)⟩⟩, .regular ⟨.polynomial 25,[20, 73],⟨areaIndex (1,3,5),true,(70863/100000)⟩⟩,
   .regular ⟨.polynomial 26,[11, 114, 101],⟨areaIndex (0,1,3),true,(153463/500000)⟩⟩, .regular ⟨.polynomial 27,[20, 101, 95],⟨areaIndex (1,2,4),true,(298653/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[103, 102, 17],⟨areaIndex (1,3,4),true,(300983/1000000)⟩⟩, .regular ⟨.polynomial 29,[97, 93, 26],⟨areaIndex (2,4,8),true,(59939/200000)⟩⟩,
   .regular ⟨.polynomial 30,[40, 20, 77],⟨areaIndex (2,5,9),true,(325939/1000000)⟩⟩, .regular ⟨.polynomial 31,[95, 21, 76],⟨areaIndex (2,8,9),true,(150947/500000)⟩⟩,
   .regular ⟨.polynomial 32,[88, 26, 80],⟨areaIndex (3,5,7),true,(301293/1000000)⟩⟩, .regular ⟨.polynomial 33,[89, 14, 79],⟨areaIndex (3,5,9),true,(343797/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[85, 31, 82],⟨areaIndex (4,5,7),true,(59939/200000)⟩⟩, .regular ⟨.polynomial 0,[8, 121, 129, 52, 76],⟨areaIndex (0,1,4),true,(66967/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(66967/250000)⟩, ⟨areaIndex (4,5,7),true,(59939/200000)⟩, ⟨areaIndex (3,5,9),true,(343797/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(301293/1000000)⟩, ⟨areaIndex (2,8,9),true,(150947/500000)⟩, ⟨areaIndex (2,5,9),true,(325939/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(59939/200000)⟩, ⟨areaIndex (1,3,4),true,(300983/1000000)⟩, ⟨areaIndex (1,2,4),true,(298653/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(153463/500000)⟩, ⟨areaIndex (1,3,5),true,(70863/100000)⟩, ⟨areaIndex (2,5,8),true,(29051/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 1,[132, 105, 37, 8, 79],⟨areaIndex (1,2,5),true,(308319/1000000)⟩⟩, .regular ⟨.polynomial 2,[0, 107, 115, 108, 64],⟨areaIndex (1,2,3),true,(131897/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 5, 113, 109, 72],⟨areaIndex (2,3,7),true,(26329/250000)⟩⟩, .regular ⟨.polynomial 6,[3, 100, 125, 10, 71],⟨areaIndex (0,3,4),true,(265199/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[134, 101, 126, 14, 81],⟨areaIndex (1,4,5),true,(568591/1000000)⟩⟩, .regular ⟨.polynomial 36,[42, 92, 127, 16, 69],⟨areaIndex (0,5,8),true,(16469/100000)⟩⟩,
   .regular ⟨.polynomial 37,[43, 88, 0, 11, 79],⟨areaIndex (2,5,8),true,(134321/1000000)⟩⟩, .regular ⟨.polynomial 9,[91, 5, 107, 17, 0, 118, 20],⟨areaIndex (2,5,7),true,(120963/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[113, 29, 130, 37, 45, 118, 87],⟨areaIndex (1,5,7),true,(257091/1000000)⟩⟩, .regular ⟨.polynomial 39,[11, 38, 14, 120, 115, 0, 45],⟨areaIndex (1,7,9),true,(51241/500000)⟩⟩,
   .regular ⟨.polynomial 40,[19, 2, 121, 47, 134, 9, 46],⟨areaIndex (0,1,7),true,(143707/1000000)⟩⟩, .regular ⟨.polynomial 13,[5, 37, 93, 31, 129, 111, 25],⟨areaIndex (2,5,7),true,(64127/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(64127/500000)⟩, ⟨areaIndex (0,1,7),true,(143707/1000000)⟩, ⟨areaIndex (1,7,9),true,(51241/500000)⟩,
   ⟨areaIndex (1,5,7),true,(257091/1000000)⟩, ⟨areaIndex (2,5,7),true,(120963/1000000)⟩, ⟨areaIndex (2,5,8),true,(134321/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(16469/100000)⟩, ⟨areaIndex (1,4,5),true,(568591/1000000)⟩, ⟨areaIndex (0,3,4),true,(265199/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(26329/250000)⟩, ⟨areaIndex (1,2,3),true,(131897/1000000)⟩, ⟨areaIndex (1,2,5),true,(308319/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 41,[19, 96, 122, 104, 123, 99, 28],⟨areaIndex (1,5,8),true,(87843/500000)⟩⟩, .regular ⟨.polynomial 42,[21, 97, 8, 113, 12, 46, 77],⟨areaIndex (1,7,8),true,(131251/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[3, 138, 125],⟨areaIndex (0,1,3),true,(329707/1000000)⟩⟩, .regular ⟨.polynomial 44,[52, 92, 122],⟨areaIndex (0,2,3),true,(507863/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[53, 89, 21],⟨areaIndex (0,2,9),true,(69901/500000)⟩⟩, .regular ⟨.polynomial 46,[94, 139, 52],⟨areaIndex (0,3,4),false,(492137/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[88, 129, 9],⟨areaIndex (3,5,7),false,(8001/12500)⟩⟩, .regular ⟨.polynomial 48,[89, 6, 111],⟨areaIndex (1,3,8),false,(144297/200000)⟩⟩,
   .regular ⟨.polynomial 19,[17, 120, 50],⟨areaIndex (2,3,8),true,(313609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[101, 18, 145, 41, 141, 27, 116],⟨areaIndex (4,7,8),true,(57999/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[97, 109, 16, 142, 146, 47, 25],⟨areaIndex (3,7,8),true,(122631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[96, 106, 140, 38, 155, 22, 137],⟨areaIndex (1,2,7),true,(115751/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(115751/1000000)⟩, ⟨areaIndex (3,7,8),true,(122631/1000000)⟩, ⟨areaIndex (4,7,8),true,(57999/500000)⟩,
   ⟨areaIndex (2,3,8),true,(313609/1000000)⟩, ⟨areaIndex (1,3,8),false,(144297/200000)⟩, ⟨areaIndex (3,5,7),false,(8001/12500)⟩,
   ⟨areaIndex (0,3,4),false,(492137/1000000)⟩, ⟨areaIndex (0,2,9),true,(69901/500000)⟩, ⟨areaIndex (0,2,3),true,(507863/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(329707/1000000)⟩, ⟨areaIndex (1,7,8),true,(131251/1000000)⟩, ⟨areaIndex (1,5,8),true,(87843/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 1, 10, 135, 138, 130, 28],⟨areaIndex (2,7,9),true,(59963/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[92, 106, 15, 11, 32, 120, 119],⟨areaIndex (3,4,7),true,(58791/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[62, 118, 19, 5, 9, 102, 99],⟨areaIndex (0,8,9),false,(95223/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[63, 119, 20, 6, 135, 91],⟨areaIndex (2,4,8),false,(643091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[92, 29, 16, 132, 156, 65],⟨areaIndex (0,2,7),true,(33587/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[93, 116, 22, 35, 66, 151],⟨areaIndex (0,5,8),true,(22369/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[94, 117, 23, 36, 136, 124, 32],⟨areaIndex (3,8,9),true,(178259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[3, 9, 131, 135, 65, 43],⟨areaIndex (3,4,7),false,(50901/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[94, 113, 7, 132, 69, 2, 150],⟨areaIndex (0,5,7),true,(34751/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[14, 117, 10, 125, 68, 1],⟨areaIndex (3,4,8),false,(254059/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[20, 118],⟨areaIndex (1,3,5),true,(731101/1000000)⟩⟩, .regular ⟨.polynomial 27,[11, 145, 139],⟨areaIndex (1,2,4),true,(301751/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(301751/1000000)⟩, ⟨areaIndex (1,3,5),true,(731101/1000000)⟩, ⟨areaIndex (3,4,8),false,(254059/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(34751/100000)⟩, ⟨areaIndex (3,4,7),false,(50901/200000)⟩, ⟨areaIndex (3,8,9),true,(178259/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(22369/125000)⟩, ⟨areaIndex (0,2,7),true,(33587/200000)⟩, ⟨areaIndex (2,4,8),false,(643091/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(95223/125000)⟩, ⟨areaIndex (3,4,7),true,(58791/500000)⟩, ⟨areaIndex (2,7,9),true,(59963/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 28,[147, 146, 10],⟨areaIndex (1,3,4),true,(151791/500000)⟩⟩, .regular ⟨.polynomial 29,[141, 137, 15],⟨areaIndex (2,4,8),true,(150999/500000)⟩⟩,
   .regular ⟨.polynomial 30,[26, 13, 121],⟨areaIndex (2,5,9),true,(17059/50000)⟩⟩, .regular ⟨.polynomial 31,[139, 14, 120],⟨areaIndex (2,8,9),true,(152963/500000)⟩⟩,
   .regular ⟨.polynomial 32,[132, 17, 124],⟨areaIndex (3,5,7),true,(308631/1000000)⟩⟩, .regular ⟨.polynomial 33,[133, 10, 123],⟨areaIndex (3,5,9),true,(364259/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[129, 20, 126],⟨areaIndex (4,5,7),true,(150999/500000)⟩⟩, .regular ⟨.polynomial 0,[28, 165, 173, 39, 120],⟨areaIndex (0,1,4),true,(36/125)⟩⟩,
   .regular ⟨.polynomial 1,[176, 149, 81, 8, 123],⟨areaIndex (1,2,5),true,(155379/500000)⟩⟩, .regular ⟨.polynomial 2,[0, 151, 159, 152, 108],⟨areaIndex (1,2,3),true,(66109/500000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 5, 157, 153, 116],⟨areaIndex (2,3,7),true,(53197/500000)⟩⟩, .regular ⟨.polynomial 6,[3, 144, 169, 10, 115],⟨areaIndex (0,3,4),true,(269369/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(269369/1000000)⟩, ⟨areaIndex (2,3,7),true,(53197/500000)⟩, ⟨areaIndex (1,2,3),true,(66109/500000)⟩,
   ⟨areaIndex (1,2,5),true,(155379/500000)⟩, ⟨areaIndex (0,1,4),true,(36/125)⟩, ⟨areaIndex (4,5,7),true,(150999/500000)⟩,
   ⟨areaIndex (3,5,9),true,(364259/1000000)⟩, ⟨areaIndex (3,5,7),true,(308631/1000000)⟩, ⟨areaIndex (2,8,9),true,(152963/500000)⟩,
   ⟨areaIndex (2,5,9),true,(17059/50000)⟩, ⟨areaIndex (2,4,8),true,(150999/500000)⟩, ⟨areaIndex (1,3,4),true,(151791/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 35,[178, 145, 170, 13, 125],⟨areaIndex (1,4,5),true,(586309/1000000)⟩⟩, .regular ⟨.polynomial 37,[86, 131, 19, 10, 122],⟨areaIndex (2,5,8),true,(142701/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[134, 4, 150, 15, 0, 161, 30],⟨areaIndex (2,5,7),true,(32419/250000)⟩⟩, .regular ⟨.polynomial 10,[148, 40, 173, 162, 176, 161, 33],⟨areaIndex (1,5,7),true,(289449/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 28, 13, 163, 158, 0, 88],⟨areaIndex (1,7,9),true,(27787/250000)⟩⟩, .regular ⟨.polynomial 40,[38, 2, 164, 90, 177, 8, 89],⟨areaIndex (0,1,7),true,(75081/500000)⟩⟩,
   .regular ⟨.polynomial 13,[24, 29, 136, 25, 172, 154, 27],⟨areaIndex (2,5,7),true,(66699/500000)⟩⟩, .regular ⟨.polynomial 41,[18, 139, 165, 147, 166, 142, 23],⟨areaIndex (1,5,8),true,(1789/10000)⟩⟩,
   .regular ⟨.polynomial 42,[20, 140, 7, 156, 11, 34, 120],⟨areaIndex (1,7,8),true,(134573/1000000)⟩⟩, .regular ⟨.polynomial 43,[3, 181, 168],⟨areaIndex (0,1,3),true,(168081/500000)⟩⟩,
   .regular ⟨.polynomial 49,[14, 180, 126],⟨areaIndex (0,1,5),true,(100423/1000000)⟩⟩, .regular ⟨.polynomial 45,[96, 132, 20],⟨areaIndex (0,2,9),true,(155043/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(155043/1000000)⟩, ⟨areaIndex (0,1,5),true,(100423/1000000)⟩, ⟨areaIndex (0,1,3),true,(168081/500000)⟩,
   ⟨areaIndex (1,7,8),true,(134573/1000000)⟩, ⟨areaIndex (1,5,8),true,(1789/10000)⟩, ⟨areaIndex (2,5,7),true,(66699/500000)⟩,
   ⟨areaIndex (0,1,7),true,(75081/500000)⟩, ⟨areaIndex (1,7,9),true,(27787/250000)⟩, ⟨areaIndex (1,5,7),true,(289449/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(32419/250000)⟩, ⟨areaIndex (2,5,8),true,(142701/1000000)⟩, ⟨areaIndex (1,4,5),true,(586309/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 48,[130, 4, 152],⟨areaIndex (1,3,8),false,(718271/1000000)⟩⟩, .regular ⟨.polynomial 19,[14, 161, 38],⟨areaIndex (2,3,8),true,(12881/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[142, 15, 186, 33, 182, 24, 157],⟨areaIndex (4,7,8),true,(58127/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[138, 150, 33, 183, 187, 37, 22],⟨areaIndex (3,7,8),true,(62257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[137, 147, 181, 31, 196, 19, 178],⟨areaIndex (1,2,7),true,(116009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 1, 8, 176, 179, 171, 25],⟨areaIndex (2,7,9),true,(120569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[133, 147, 13, 9, 29, 161, 160],⟨areaIndex (3,4,7),true,(117889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[103, 159, 17, 5, 7, 143, 140],⟨areaIndex (0,8,9),false,(379681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[104, 160, 18, 6, 176, 132],⟨areaIndex (2,4,8),false,(633851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[133, 26, 14, 173, 197, 106],⟨areaIndex (0,2,7),true,(85867/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[134, 157, 20, 32, 107, 192],⟨areaIndex (0,5,8),true,(185549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[135, 158, 21, 33, 177, 165, 29],⟨areaIndex (3,8,9),true,(46481/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(46481/250000)⟩, ⟨areaIndex (0,5,8),true,(185549/1000000)⟩, ⟨areaIndex (0,2,7),true,(85867/500000)⟩,
   ⟨areaIndex (2,4,8),false,(633851/1000000)⟩, ⟨areaIndex (0,8,9),false,(379681/500000)⟩, ⟨areaIndex (3,4,7),true,(117889/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(120569/1000000)⟩, ⟨areaIndex (1,2,7),true,(116009/1000000)⟩, ⟨areaIndex (3,7,8),true,(62257/500000)⟩,
   ⟨areaIndex (4,7,8),true,(58127/500000)⟩, ⟨areaIndex (2,3,8),true,(12881/40000)⟩, ⟨areaIndex (1,3,8),false,(718271/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,0,5, true⟩,[3, 9, 172, 176, 109, 194, 1],⟨areaIndex (0,5,7),true,(88351/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[4, 10, 173, 177, 107, 39],⟨areaIndex (3,4,7),false,(253483/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[17, 158],⟨areaIndex (1,3,5),true,(734423/1000000)⟩⟩, .regular ⟨.polynomial 27,[10, 185, 179],⟨areaIndex (1,2,4),true,(302009/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[187, 186, 9],⟨areaIndex (1,3,4),true,(303889/1000000)⟩⟩, .regular ⟨.polynomial 29,[181, 177, 14],⟨areaIndex (2,4,8),true,(151127/500000)⟩⟩,
   .regular ⟨.polynomial 30,[23, 12, 161],⟨areaIndex (2,5,9),true,(346967/1000000)⟩⟩, .regular ⟨.polynomial 31,[179, 13, 160],⟨areaIndex (2,8,9),true,(306569/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[172, 16, 164],⟨areaIndex (3,5,7),true,(155257/500000)⟩⟩, .regular ⟨.polynomial 33,[173, 9, 163],⟨areaIndex (3,5,9),true,(92981/250000)⟩⟩,
   .regular ⟨.polynomial 34,[169, 19, 166],⟨areaIndex (4,5,7),true,(151127/500000)⟩⟩, .regular ⟨.polynomial 0,[25, 205, 24, 35, 160],⟨areaIndex (0,1,4),true,(295803/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(295803/1000000)⟩, ⟨areaIndex (4,5,7),true,(151127/500000)⟩, ⟨areaIndex (3,5,9),true,(92981/250000)⟩,
   ⟨areaIndex (3,5,7),true,(155257/500000)⟩, ⟨areaIndex (2,8,9),true,(306569/1000000)⟩, ⟨areaIndex (2,5,9),true,(346967/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(151127/500000)⟩, ⟨areaIndex (1,3,4),true,(303889/1000000)⟩, ⟨areaIndex (1,2,4),true,(302009/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(734423/1000000)⟩, ⟨areaIndex (3,4,7),false,(253483/1000000)⟩, ⟨areaIndex (0,5,7),true,(88351/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 1,[216, 189, 121, 8, 163],⟨areaIndex (1,2,5),true,(310961/1000000)⟩⟩, .regular ⟨.polynomial 2,[0, 191, 199, 192, 148],⟨areaIndex (1,2,3),true,(26449/200000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 5, 197, 193, 156],⟨areaIndex (2,3,7),true,(53327/500000)⟩⟩, .regular ⟨.polynomial 6,[3, 184, 209, 10, 155],⟨areaIndex (0,3,4),true,(135217/500000)⟩⟩,
   .regular ⟨.polynomial 35,[29, 185, 210, 13, 165],⟨areaIndex (1,4,5),true,(589713/1000000)⟩⟩, .regular ⟨.polynomial 37,[126, 171, 18, 10, 162],⟨areaIndex (2,5,8),true,(73239/500000)⟩⟩,
   .regular ⟨.polynomial 10,[187, 36, 212, 201, 215, 200, 72],⟨areaIndex (1,5,7),true,(290669/1000000)⟩⟩, .regular ⟨.polynomial 39,[9, 26, 12, 202, 197, 0, 127],⟨areaIndex (1,7,9),true,(112951/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[34, 37, 203, 129, 216, 7, 128],⟨areaIndex (0,1,7),true,(30497/200000)⟩⟩, .regular ⟨.polynomial 13,[22, 27, 175, 23, 211, 193, 25],⟨areaIndex (2,5,7),true,(2117/15625)⟩⟩,
   .regular ⟨.polynomial 41,[17, 178, 204, 186, 205, 181, 20],⟨areaIndex (1,5,8),true,(89867/500000)⟩⟩, .regular ⟨.polynomial 42,[19, 179, 6, 195, 10, 32, 159],⟨areaIndex (1,7,8),true,(33769/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(33769/250000)⟩, ⟨areaIndex (1,5,8),true,(89867/500000)⟩, ⟨areaIndex (2,5,7),true,(2117/15625)⟩,
   ⟨areaIndex (0,1,7),true,(30497/200000)⟩, ⟨areaIndex (1,7,9),true,(112951/1000000)⟩, ⟨areaIndex (1,5,7),true,(290669/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(73239/500000)⟩, ⟨areaIndex (1,4,5),true,(589713/1000000)⟩, ⟨areaIndex (0,3,4),true,(135217/500000)⟩,
   ⟨areaIndex (2,3,7),true,(53327/500000)⟩, ⟨areaIndex (1,2,3),true,(26449/200000)⟩, ⟨areaIndex (1,2,5),true,(310961/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 43,[3, 220, 207],⟨areaIndex (0,1,3),true,(67697/200000)⟩⟩, .regular ⟨.polynomial 49,[13, 219, 165],⟨areaIndex (0,1,5),true,(54113/500000)⟩⟩,
   .regular ⟨.polynomial 45,[135, 171, 19],⟨areaIndex (0,2,9),true,(16083/100000)⟩⟩, .regular ⟨.polynomial 48,[169, 4, 191],⟨areaIndex (1,3,8),false,(717437/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[13, 200, 36],⟨areaIndex (2,3,8),true,(40521/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[181, 14, 225, 31, 221, 23, 196],⟨areaIndex (4,7,8),true,(116283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[177, 189, 31, 222, 226, 35, 21],⟨areaIndex (3,7,8),true,(125023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[176, 186, 220, 30, 235, 18, 217],⟨areaIndex (1,2,7),true,(11603/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 1, 8, 215, 218, 210, 24],⟨areaIndex (2,7,9),true,(30171/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[172, 186, 13, 9, 28, 200, 199],⟨areaIndex (3,4,7),true,(4717/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[142, 198, 16, 5, 7, 182, 179],⟨areaIndex (0,8,9),false,(379191/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[143, 199, 17, 6, 21, 177],⟨areaIndex (1,3,8),false,(715173/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(715173/1000000)⟩, ⟨areaIndex (0,8,9),false,(379191/500000)⟩, ⟨areaIndex (3,4,7),true,(4717/40000)⟩,
   ⟨areaIndex (2,7,9),true,(30171/250000)⟩, ⟨areaIndex (1,2,7),true,(11603/100000)⟩, ⟨areaIndex (3,7,8),true,(125023/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(116283/1000000)⟩, ⟨areaIndex (2,3,8),true,(40521/125000)⟩, ⟨areaIndex (1,3,8),false,(717437/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(16083/100000)⟩, ⟨areaIndex (0,1,5),true,(54113/500000)⟩, ⟨areaIndex (0,1,3),true,(67697/200000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[144, 200, 18, 7, 216, 172],⟨areaIndex (2,4,8),false,(629687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[173, 26, 15, 213, 237, 146],⟨areaIndex (0,2,7),true,(86639/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[174, 197, 20, 32, 147, 232],⟨areaIndex (0,5,8),true,(188523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[175, 198, 21, 33, 217, 205, 29],⟨areaIndex (3,8,9),true,(18863/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,5, true⟩,[3, 10, 212, 216, 149, 234, 1],⟨areaIndex (0,5,7),true,(356523/1000000)⟩⟩, .regular ⟨.polynomial 25,[17, 197],⟨areaIndex (1,3,5),true,(367463/500000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 224, 218],⟨areaIndex (1,2,4),true,(30203/100000)⟩⟩, .regular ⟨.polynomial 28,[226, 225, 9],⟨areaIndex (1,3,4),true,(12157/40000)⟩⟩,
   .regular ⟨.polynomial 29,[220, 216, 14],⟨areaIndex (2,4,8),true,(302283/1000000)⟩⟩, .regular ⟨.polynomial 30,[23, 12, 200],⟨areaIndex (2,5,9),true,(87293/250000)⟩⟩,
   .regular ⟨.polynomial 31,[218, 13, 199],⟨areaIndex (2,8,9),true,(76671/250000)⟩⟩, .regular ⟨.polynomial 32,[211, 16, 203],⟨areaIndex (3,5,7),true,(311023/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(311023/1000000)⟩, ⟨areaIndex (2,8,9),true,(76671/250000)⟩, ⟨areaIndex (2,5,9),true,(87293/250000)⟩,
   ⟨areaIndex (2,4,8),true,(302283/1000000)⟩, ⟨areaIndex (1,3,4),true,(12157/40000)⟩, ⟨areaIndex (1,2,4),true,(30203/100000)⟩,
   ⟨areaIndex (1,3,5),true,(367463/500000)⟩, ⟨areaIndex (0,5,7),true,(356523/1000000)⟩, ⟨areaIndex (3,8,9),true,(18863/100000)⟩,
   ⟨areaIndex (0,5,8),true,(188523/1000000)⟩, ⟨areaIndex (0,2,7),true,(86639/500000)⟩, ⟨areaIndex (2,4,8),false,(629687/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 33,[212, 8, 202],⟨areaIndex (3,5,9),true,(37463/100000)⟩⟩, .regular ⟨.polynomial 0,[24, 243, 23, 33, 198],⟨areaIndex (0,1,4),true,(300153/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[254, 227, 159, 7, 201],⟨areaIndex (1,2,5),true,(310977/1000000)⟩⟩, .regular ⟨.polynomial 2,[0, 229, 237, 230, 186],⟨areaIndex (1,2,3),true,(132247/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 4, 235, 231, 194],⟨areaIndex (2,3,7),true,(53361/500000)⟩⟩, .regular ⟨.polynomial 6,[3, 222, 247, 9, 193],⟨areaIndex (0,3,4),true,(270921/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[28, 223, 248, 12, 203],⟨areaIndex (1,4,5),true,(295467/500000)⟩⟩, .regular ⟨.polynomial 37,[164, 209, 16, 9, 200],⟨areaIndex (2,5,8),true,(148123/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[250, 220, 17, 225, 205],⟨areaIndex (4,5,8),true,(23313/250000)⟩⟩, .regular ⟨.polynomial 10,[226, 36, 251, 240, 254, 239, 111],⟨areaIndex (1,5,7),true,(72777/250000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 26, 12, 241, 236, 0, 166],⟨areaIndex (1,7,9),true,(113577/1000000)⟩⟩, .regular ⟨.polynomial 40,[34, 37, 242, 168, 255, 8, 167],⟨areaIndex (0,1,7),true,(153609/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(153609/1000000)⟩, ⟨areaIndex (1,7,9),true,(113577/1000000)⟩, ⟨areaIndex (1,5,7),true,(72777/250000)⟩,
   ⟨areaIndex (4,5,8),true,(23313/250000)⟩, ⟨areaIndex (2,5,8),true,(148123/1000000)⟩, ⟨areaIndex (1,4,5),true,(295467/500000)⟩,
   ⟨areaIndex (0,3,4),true,(270921/1000000)⟩, ⟨areaIndex (2,3,7),true,(53361/500000)⟩, ⟨areaIndex (1,2,3),true,(132247/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(310977/1000000)⟩, ⟨areaIndex (0,1,4),true,(300153/1000000)⟩, ⟨areaIndex (3,5,9),true,(37463/100000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 13,[21, 27, 214, 22, 250, 232, 25],⟨areaIndex (2,5,7),true,(68177/500000)⟩⟩, .regular ⟨.polynomial 42,[18, 217, 6, 233, 10, 31, 197],⟨areaIndex (1,7,8),true,(6761/50000)⟩⟩,
   .regular ⟨.polynomial 43,[2, 258, 245],⟨areaIndex (0,1,3),true,(339609/1000000)⟩⟩, .regular ⟨.polynomial 49,[13, 257, 203],⟨areaIndex (0,1,5),true,(1759/15625)⟩⟩,
   .regular ⟨.polynomial 45,[173, 209, 18],⟨areaIndex (0,2,9),true,(32607/200000)⟩⟩, .regular ⟨.polynomial 19,[12, 237, 34],⟨areaIndex (2,3,8),true,(64949/200000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 36, 222],⟨areaIndex (4,5,7),true,(60507/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[219, 14, 263, 29, 259, 22, 234],⟨areaIndex (4,7,8),true,(58143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[215, 11, 29, 260, 264, 34, 20],⟨areaIndex (3,7,8),true,(31297/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[214, 224, 258, 28, 273, 18, 255],⟨areaIndex (1,2,7),true,(1813/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[34, 1, 8, 253, 256, 248, 23],⟨areaIndex (2,7,9),true,(120787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[210, 224, 12, 9, 27, 238, 237],⟨areaIndex (3,4,7),true,(117929/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(117929/1000000)⟩, ⟨areaIndex (2,7,9),true,(120787/1000000)⟩, ⟨areaIndex (1,2,7),true,(1813/15625)⟩,
   ⟨areaIndex (3,7,8),true,(31297/250000)⟩, ⟨areaIndex (4,7,8),true,(58143/500000)⟩, ⟨areaIndex (4,5,7),true,(60507/200000)⟩,
   ⟨areaIndex (2,3,8),true,(64949/200000)⟩, ⟨areaIndex (0,2,9),true,(32607/200000)⟩, ⟨areaIndex (0,1,5),true,(1759/15625)⟩,
   ⟨areaIndex (0,1,3),true,(339609/1000000)⟩, ⟨areaIndex (1,7,8),true,(6761/50000)⟩, ⟨areaIndex (2,5,7),true,(68177/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[180, 236, 16, 6, 7, 220, 217],⟨areaIndex (0,8,9),false,(757987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[181, 237, 17, 7, 21, 215],⟨areaIndex (1,3,8),false,(713377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[210, 7, 13, 250, 274, 183],⟨areaIndex (0,2,7),true,(173917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[211, 18, 19, 30, 184, 269],⟨areaIndex (0,5,8),true,(2969/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[212, 19, 20, 31, 254, 242, 27],⟨areaIndex (3,8,9),true,(189567/1000000)⟩⟩, .regular ⟨.polynomial 25,[15, 233],⟨areaIndex (1,3,5),true,(73507/100000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 260, 254],⟨areaIndex (1,2,4),true,(18877/62500)⟩⟩, .regular ⟨.polynomial 28,[262, 261, 7],⟨areaIndex (1,3,4),true,(303929/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[256, 252, 12],⟨areaIndex (2,4,8),true,(151143/500000)⟩⟩, .regular ⟨.polynomial 30,[20, 10, 236],⟨areaIndex (2,5,9),true,(350141/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[254, 11, 235],⟨areaIndex (2,8,9),true,(306787/1000000)⟩⟩, .regular ⟨.polynomial 32,[247, 14, 239],⟨areaIndex (3,5,7),true,(77797/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(77797/250000)⟩, ⟨areaIndex (2,8,9),true,(306787/1000000)⟩, ⟨areaIndex (2,5,9),true,(350141/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(151143/500000)⟩, ⟨areaIndex (1,3,4),true,(303929/1000000)⟩, ⟨areaIndex (1,2,4),true,(18877/62500)⟩,
   ⟨areaIndex (1,3,5),true,(73507/100000)⟩, ⟨areaIndex (3,8,9),true,(189567/1000000)⟩, ⟨areaIndex (0,5,8),true,(2969/15625)⟩,
   ⟨areaIndex (0,2,7),true,(173917/1000000)⟩, ⟨areaIndex (1,3,8),false,(713377/1000000)⟩, ⟨areaIndex (0,8,9),false,(757987/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 33,[248, 7, 238],⟨areaIndex (3,5,9),true,(375567/1000000)⟩⟩, .regular ⟨.polynomial 0,[22, 279, 21, 31, 234],⟨areaIndex (0,1,4),true,(302439/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[290, 263, 195, 7, 237],⟨areaIndex (1,2,5),true,(310979/1000000)⟩⟩, .regular ⟨.polynomial 5,[35, 3, 270, 266, 229],⟨areaIndex (2,3,7),true,(13343/125000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 257, 282, 8, 228],⟨areaIndex (0,3,4),true,(54233/200000)⟩⟩, .regular ⟨.polynomial 35,[25, 258, 283, 11, 238],⟨areaIndex (1,4,5),true,(147877/250000)⟩⟩,
   .regular ⟨.polynomial 37,[199, 244, 14, 8, 235],⟨areaIndex (2,5,8),true,(37231/250000)⟩⟩, .regular ⟨.polynomial 50,[285, 255, 15, 260, 240],⟨areaIndex (4,5,8),true,(93409/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[261, 32, 286, 275, 289, 274, 146],⟨areaIndex (1,5,7),true,(7283/25000)⟩⟩, .regular ⟨.polynomial 39,[8, 23, 11, 276, 271, 0, 201],⟨areaIndex (1,7,9),true,(56909/500000)⟩⟩,
   .regular ⟨.polynomial 40,[31, 33, 277, 203, 290, 7, 202],⟨areaIndex (0,1,7),true,(154101/1000000)⟩⟩, .regular ⟨.polynomial 13,[19, 24, 249, 20, 285, 267, 22],⟨areaIndex (2,5,7),true,(136767/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(136767/1000000)⟩, ⟨areaIndex (0,1,7),true,(154101/1000000)⟩, ⟨areaIndex (1,7,9),true,(56909/500000)⟩,
   ⟨areaIndex (1,5,7),true,(7283/25000)⟩, ⟨areaIndex (4,5,8),true,(93409/1000000)⟩, ⟨areaIndex (2,5,8),true,(37231/250000)⟩,
   ⟨areaIndex (1,4,5),true,(147877/250000)⟩, ⟨areaIndex (0,3,4),true,(54233/200000)⟩, ⟨areaIndex (2,3,7),true,(13343/125000)⟩,
   ⟨areaIndex (1,2,5),true,(310979/1000000)⟩, ⟨areaIndex (0,1,4),true,(302439/1000000)⟩, ⟨areaIndex (3,5,9),true,(375567/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 42,[17, 252, 6, 268, 9, 28, 232],⟨areaIndex (1,7,8),true,(67641/500000)⟩⟩, .regular ⟨.polynomial 43,[2, 293, 280],⟨areaIndex (0,1,3),true,(340101/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 292, 238],⟨areaIndex (0,1,5),true,(57431/500000)⟩⟩, .regular ⟨.polynomial 45,[208, 244, 17],⟨areaIndex (0,2,9),true,(41001/250000)⟩⟩,
   .regular ⟨.polynomial 19,[12, 272, 31],⟨areaIndex (2,3,8),true,(81233/250000)⟩⟩, .regular ⟨.polynomial 51,[9, 33, 257],⟨areaIndex (4,5,7),true,(60539/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[249, 10, 26, 294, 298, 30, 18],⟨areaIndex (3,7,8),true,(15657/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[29, 0, 6, 286, 289, 281, 20],⟨areaIndex (2,7,9),true,(12087/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[243, 257, 10, 7, 24, 271, 270],⟨areaIndex (3,4,7),true,(11793/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[213, 269, 14, 4, 5, 253, 250],⟨areaIndex (0,8,9),false,(378903/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[214, 270, 15, 5, 54, 248],⟨areaIndex (1,3,8),false,(712503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[243, 5, 11, 283, 307, 216],⟨areaIndex (0,2,7),true,(87111/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(87111/500000)⟩, ⟨areaIndex (1,3,8),false,(712503/1000000)⟩, ⟨areaIndex (0,8,9),false,(378903/500000)⟩,
   ⟨areaIndex (3,4,7),true,(11793/100000)⟩, ⟨areaIndex (2,7,9),true,(12087/100000)⟩, ⟨areaIndex (3,7,8),true,(15657/125000)⟩,
   ⟨areaIndex (4,5,7),true,(60539/200000)⟩, ⟨areaIndex (2,3,8),true,(81233/250000)⟩, ⟨areaIndex (0,2,9),true,(41001/250000)⟩,
   ⟨areaIndex (0,1,5),true,(57431/500000)⟩, ⟨areaIndex (0,1,3),true,(340101/1000000)⟩, ⟨areaIndex (1,7,8),true,(67641/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[244, 16, 17, 27, 217, 302],⟨areaIndex (0,5,8),true,(19077/100000)⟩⟩, .regular ⟨.polynomial 25,[12, 265],⟨areaIndex (1,3,5),true,(183783/250000)⟩⟩,
   .regular ⟨.polynomial 28,[293, 292, 5],⟨areaIndex (1,3,4),true,(30393/100000)⟩⟩, .regular ⟨.polynomial 30,[15, 7, 266],⟨areaIndex (2,5,9),true,(350637/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[284, 8, 265],⟨areaIndex (2,8,9),true,(30687/100000)⟩⟩, .regular ⟨.polynomial 32,[277, 10, 269],⟨areaIndex (3,5,7),true,(38907/125000)⟩⟩,
   .regular ⟨.polynomial 0,[16, 308, 15, 25, 263],⟨areaIndex (0,1,4),true,(151781/500000)⟩⟩, .regular ⟨.polynomial 5,[63, 1, 298, 294, 257],⟨areaIndex (2,3,7),true,(53377/500000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 285, 310, 5, 256],⟨areaIndex (0,3,4),true,(54257/200000)⟩⟩, .regular ⟨.polynomial 35,[18, 286, 311, 7, 266],⟨areaIndex (1,4,5),true,(295899/500000)⟩⟩,
   .regular ⟨.polynomial 37,[227, 272, 9, 6, 263],⟨areaIndex (2,5,8),true,(37333/250000)⟩⟩, .regular ⟨.polynomial 50,[313, 283, 10, 288, 268],⟨areaIndex (4,5,8),true,(93489/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(93489/1000000)⟩, ⟨areaIndex (2,5,8),true,(37333/250000)⟩, ⟨areaIndex (1,4,5),true,(295899/500000)⟩,
   ⟨areaIndex (0,3,4),true,(54257/200000)⟩, ⟨areaIndex (2,3,7),true,(53377/500000)⟩, ⟨areaIndex (0,1,4),true,(151781/500000)⟩,
   ⟨areaIndex (3,5,7),true,(38907/125000)⟩, ⟨areaIndex (2,8,9),true,(30687/100000)⟩, ⟨areaIndex (2,5,9),true,(350637/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(30393/100000)⟩, ⟨areaIndex (1,3,5),true,(183783/250000)⟩, ⟨areaIndex (0,5,8),true,(19077/100000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 40,[22, 24, 303, 229, 316, 33, 228],⟨areaIndex (0,1,7),true,(15433/100000)⟩⟩, .regular ⟨.polynomial 13,[12, 17, 275, 13, 311, 293, 15],⟨areaIndex (2,5,7),true,(68489/500000)⟩⟩,
   .regular ⟨.polynomial 42,[43, 278, 4, 294, 35, 54, 258],⟨areaIndex (1,7,8),true,(8457/62500)⟩⟩, .regular ⟨.polynomial 43,[2, 319, 306],⟨areaIndex (0,1,3),true,(34033/100000)⟩⟩,
   .regular ⟨.polynomial 49,[9, 318, 264],⟨areaIndex (0,1,5),true,(23197/200000)⟩⟩, .regular ⟨.polynomial 45,[234, 270, 13],⟨areaIndex (0,2,9),true,(329/2000)⟩⟩,
   .regular ⟨.polynomial 19,[10, 298, 23],⟨areaIndex (2,3,8),true,(32501/100000)⟩⟩, .regular ⟨.polynomial 51,[7, 59, 283],⟨areaIndex (4,5,7),true,(12111/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[275, 8, 19, 320, 324, 23, 14],⟨areaIndex (3,7,8),true,(125289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[22, 0, 6, 312, 315, 307, 16],⟨areaIndex (2,7,9),true,(24183/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[238, 294, 11, 3, 4, 278, 275],⟨areaIndex (0,8,9),false,(757713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[239, 295, 12, 4, 79, 273],⟨areaIndex (1,3,8),false,(712057/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(712057/1000000)⟩, ⟨areaIndex (0,8,9),false,(757713/1000000)⟩, ⟨areaIndex (2,7,9),true,(24183/200000)⟩,
   ⟨areaIndex (3,7,8),true,(125289/1000000)⟩, ⟨areaIndex (4,5,7),true,(12111/40000)⟩, ⟨areaIndex (2,3,8),true,(32501/100000)⟩,
   ⟨areaIndex (0,2,9),true,(329/2000)⟩, ⟨areaIndex (0,1,5),true,(23197/200000)⟩, ⟨areaIndex (0,1,3),true,(34033/100000)⟩,
   ⟨areaIndex (1,7,8),true,(8457/62500)⟩, ⟨areaIndex (2,5,7),true,(68489/500000)⟩, ⟨areaIndex (0,1,7),true,(15433/100000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[268, 4, 10, 308, 332, 241],⟨areaIndex (0,2,7),true,(87189/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[269, 13, 14, 52, 242, 327],⟨areaIndex (0,5,8),true,(95577/500000)⟩⟩,
   .regular ⟨.polynomial 25,[11, 290],⟨areaIndex (1,3,5),true,(367581/500000)⟩⟩, .regular ⟨.polynomial 30,[13, 5, 290],⟨areaIndex (2,5,9),true,(350893/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[308, 6, 289],⟨areaIndex (2,8,9),true,(61383/200000)⟩⟩, .regular ⟨.polynomial 32,[301, 8, 293],⟨areaIndex (3,5,7),true,(311289/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[14, 332, 13, 21, 287],⟨areaIndex (0,1,4),true,(38013/125000)⟩⟩, .regular ⟨.polynomial 5,[87, 1, 322, 318, 281],⟨areaIndex (2,3,7),true,(53379/500000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 309, 334, 29, 280],⟨areaIndex (0,3,4),true,(135671/500000)⟩⟩, .regular ⟨.polynomial 35,[16, 310, 335, 6, 290],⟨areaIndex (1,4,5),true,(29597/50000)⟩⟩,
   .regular ⟨.polynomial 37,[251, 296, 8, 6, 287],⟨areaIndex (2,5,8),true,(149541/1000000)⟩⟩, .regular ⟨.polynomial 50,[337, 307, 9, 312, 292],⟨areaIndex (4,5,8),true,(9353/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(9353/100000)⟩, ⟨areaIndex (2,5,8),true,(149541/1000000)⟩, ⟨areaIndex (1,4,5),true,(29597/50000)⟩,
   ⟨areaIndex (0,3,4),true,(135671/500000)⟩, ⟨areaIndex (2,3,7),true,(53379/500000)⟩, ⟨areaIndex (0,1,4),true,(38013/125000)⟩,
   ⟨areaIndex (3,5,7),true,(311289/1000000)⟩, ⟨areaIndex (2,8,9),true,(61383/200000)⟩, ⟨areaIndex (2,5,9),true,(350893/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(367581/500000)⟩, ⟨areaIndex (0,5,8),true,(95577/500000)⟩, ⟨areaIndex (0,2,7),true,(87189/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 40,[20, 22, 327, 253, 340, 57, 252],⟨areaIndex (0,1,7),true,(38611/250000)⟩⟩, .regular ⟨.polynomial 13,[11, 15, 299, 12, 335, 317, 14],⟨areaIndex (2,5,7),true,(68543/500000)⟩⟩,
   .regular ⟨.polynomial 42,[67, 302, 4, 318, 59, 78, 282],⟨areaIndex (1,7,8),true,(135327/1000000)⟩⟩, .regular ⟨.polynomial 43,[2, 343, 330],⟨areaIndex (0,1,3),true,(85111/250000)⟩⟩,
   .regular ⟨.polynomial 49,[9, 342, 288],⟨areaIndex (0,1,5),true,(116527/1000000)⟩⟩, .regular ⟨.polynomial 45,[258, 294, 13],⟨areaIndex (0,2,9),true,(41189/250000)⟩⟩,
   .regular ⟨.polynomial 19,[10, 322, 21],⟨areaIndex (2,3,8),true,(325047/1000000)⟩⟩, .regular ⟨.polynomial 51,[7, 83, 307],⟨areaIndex (4,5,7),true,(9463/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[299, 8, 18, 344, 348, 47, 14],⟨areaIndex (3,7,8),true,(25061/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[21, 0, 6, 336, 339, 331, 16],⟨areaIndex (2,7,9),true,(60469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[262, 318, 11, 3, 4, 302, 299],⟨areaIndex (0,8,9),false,(151533/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[263, 319, 12, 4, 103, 297],⟨areaIndex (1,3,8),false,(711829/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(711829/1000000)⟩, ⟨areaIndex (0,8,9),false,(151533/200000)⟩, ⟨areaIndex (2,7,9),true,(60469/500000)⟩,
   ⟨areaIndex (3,7,8),true,(25061/200000)⟩, ⟨areaIndex (4,5,7),true,(9463/31250)⟩, ⟨areaIndex (2,3,8),true,(325047/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(41189/250000)⟩, ⟨areaIndex (0,1,5),true,(116527/1000000)⟩, ⟨areaIndex (0,1,3),true,(85111/250000)⟩,
   ⟨areaIndex (1,7,8),true,(135327/1000000)⟩, ⟨areaIndex (2,5,7),true,(68543/500000)⟩, ⟨areaIndex (0,1,7),true,(38611/250000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[292, 4, 10, 332, 356, 265],⟨areaIndex (0,2,7),true,(87229/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[293, 13, 14, 76, 266, 351],⟨areaIndex (0,5,8),true,(191351/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[11, 314],⟨areaIndex (1,3,5),true,(735177/1000000)⟩⟩, .regular ⟨.polynomial 30,[13, 5, 314],⟨areaIndex (2,5,9),true,(21939/62500)⟩⟩,
   .regular ⟨.polynomial 31,[332, 6, 313],⟨areaIndex (2,8,9),true,(153469/500000)⟩⟩, .regular ⟨.polynomial 32,[325, 8, 317],⟨areaIndex (3,5,7),true,(62261/200000)⟩⟩,
   .regular ⟨.polynomial 0,[14, 356, 13, 21, 311],⟨areaIndex (0,1,4),true,(304369/1000000)⟩⟩, .regular ⟨.polynomial 5,[111, 1, 346, 342, 305],⟨areaIndex (2,3,7),true,(2669/25000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 333, 358, 53, 304],⟨areaIndex (0,3,4),true,(27137/100000)⟩⟩, .regular ⟨.polynomial 35,[16, 334, 359, 6, 314],⟨areaIndex (1,4,5),true,(592009/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[275, 320, 8, 6, 311],⟨areaIndex (2,5,8),true,(9353/62500)⟩⟩, .regular ⟨.polynomial 50,[361, 331, 9, 336, 316],⟨areaIndex (4,5,8),true,(1871/20000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(1871/20000)⟩, ⟨areaIndex (2,5,8),true,(9353/62500)⟩, ⟨areaIndex (1,4,5),true,(592009/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(27137/100000)⟩, ⟨areaIndex (2,3,7),true,(2669/25000)⟩, ⟨areaIndex (0,1,4),true,(304369/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(62261/200000)⟩, ⟨areaIndex (2,8,9),true,(153469/500000)⟩, ⟨areaIndex (2,5,9),true,(21939/62500)⟩,
   ⟨areaIndex (1,3,5),true,(735177/1000000)⟩, ⟨areaIndex (0,5,8),true,(191351/1000000)⟩, ⟨areaIndex (0,2,7),true,(87229/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 40,[20, 22, 351, 277, 364, 81, 276],⟨areaIndex (0,1,7),true,(154501/1000000)⟩⟩, .regular ⟨.polynomial 13,[11, 15, 323, 12, 359, 341, 14],⟨areaIndex (2,5,7),true,(68571/500000)⟩⟩,
   .regular ⟨.polynomial 42,[91, 326, 4, 342, 83, 102, 306],⟨areaIndex (1,7,8),true,(27067/200000)⟩⟩, .regular ⟨.polynomial 43,[2, 367, 354],⟨areaIndex (0,1,3),true,(340501/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[9, 366, 312],⟨areaIndex (0,1,5),true,(14599/125000)⟩⟩, .regular ⟨.polynomial 45,[282, 318, 13],⟨areaIndex (0,2,9),true,(164887/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[10, 346, 21],⟨areaIndex (2,3,8),true,(65013/200000)⟩⟩, .regular ⟨.polynomial 51,[7, 107, 331],⟨areaIndex (4,5,7),true,(75709/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[323, 8, 18, 368, 372, 71, 14],⟨areaIndex (3,7,8),true,(62657/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[21, 0, 6, 360, 363, 355, 16],⟨areaIndex (2,7,9),true,(2419/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[286, 342, 11, 3, 4, 326, 323],⟨areaIndex (0,8,9),false,(757641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[315, 3, 9, 355, 379, 288],⟨areaIndex (0,2,7),true,(174499/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(174499/1000000)⟩, ⟨areaIndex (0,8,9),false,(757641/1000000)⟩, ⟨areaIndex (2,7,9),true,(2419/20000)⟩,
   ⟨areaIndex (3,7,8),true,(62657/500000)⟩, ⟨areaIndex (4,5,7),true,(75709/250000)⟩, ⟨areaIndex (2,3,8),true,(65013/200000)⟩,
   ⟨areaIndex (0,2,9),true,(164887/1000000)⟩, ⟨areaIndex (0,1,5),true,(14599/125000)⟩, ⟨areaIndex (0,1,3),true,(340501/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(27067/200000)⟩, ⟨areaIndex (2,5,7),true,(68571/500000)⟩, ⟨areaIndex (0,1,7),true,(154501/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[316, 12, 13, 99, 289, 374],⟨areaIndex (0,5,8),true,(191451/1000000)⟩⟩, .regular ⟨.polynomial 30,[11, 3, 336],⟨areaIndex (2,5,9),true,(87773/250000)⟩⟩,
   .regular ⟨.polynomial 31,[354, 4, 335],⟨areaIndex (2,8,9),true,(6139/20000)⟩⟩, .regular ⟨.polynomial 32,[347, 6, 339],⟨areaIndex (3,5,7),true,(155657/500000)⟩⟩,
   .regular ⟨.polynomial 0,[12, 378, 11, 19, 333],⟨areaIndex (0,1,4),true,(304499/1000000)⟩⟩, .regular ⟨.polynomial 5,[133, 1, 368, 364, 327],⟨areaIndex (2,3,7),true,(106761/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[295, 340, 5, 4, 331],⟨areaIndex (2,5,8),true,(74851/500000)⟩⟩, .regular ⟨.polynomial 50,[381, 351, 6, 356, 336],⟨areaIndex (4,5,8),true,(93561/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[16, 18, 371, 297, 384, 101, 296],⟨areaIndex (0,1,7),true,(154531/1000000)⟩⟩, .regular ⟨.polynomial 13,[8, 11, 343, 9, 379, 361, 10],⟨areaIndex (2,5,7),true,(137171/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 386, 373],⟨areaIndex (0,1,3),true,(340531/1000000)⟩⟩, .regular ⟨.polynomial 49,[6, 385, 331],⟨areaIndex (0,1,5),true,(58461/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(58461/500000)⟩, ⟨areaIndex (0,1,3),true,(340531/1000000)⟩, ⟨areaIndex (2,5,7),true,(137171/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(154531/1000000)⟩, ⟨areaIndex (4,5,8),true,(93561/1000000)⟩, ⟨areaIndex (2,5,8),true,(74851/500000)⟩,
   ⟨areaIndex (2,3,7),true,(106761/1000000)⟩, ⟨areaIndex (0,1,4),true,(304499/1000000)⟩, ⟨areaIndex (3,5,7),true,(155657/500000)⟩,
   ⟨areaIndex (2,8,9),true,(6139/20000)⟩, ⟨areaIndex (2,5,9),true,(87773/250000)⟩, ⟨areaIndex (0,5,8),true,(191451/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 19,[6, 364, 15],⟨areaIndex (2,3,8),true,(13003/40000)⟩⟩, .regular ⟨.polynomial 20,[3, 15, 348],⟨areaIndex (2,5,9),true,(351121/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[6, 126, 350],⟨areaIndex (4,5,7),true,(302847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[303, 359, 8, 2, 375, 331],⟨areaIndex (2,4,8),false,(156533/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[332, 8, 9, 115, 305, 390],⟨areaIndex (0,5,8),true,(95751/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,5, true⟩,[1, 129, 369, 373, 306, 391, 0],⟨areaIndex (0,5,7),true,(359463/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(359463/1000000)⟩, ⟨areaIndex (0,5,8),true,(95751/500000)⟩, ⟨areaIndex (2,4,8),false,(156533/250000)⟩,
   ⟨areaIndex (4,5,7),true,(302847/1000000)⟩, ⟨areaIndex (2,5,9),true,(351121/1000000)⟩, ⟨areaIndex (2,3,8),true,(13003/40000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(340531/1000000)⟩, ⟨areaIndex (0,1,5),true,(58461/500000)⟩,
   ⟨areaIndex (0,2,3),true,(507863/1000000)⟩, ⟨areaIndex (0,2,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),false,(492137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(359463/1000000)⟩, ⟨areaIndex (0,5,8),true,(95751/500000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(310979/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(30393/100000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(74851/500000)⟩, ⟨areaIndex (2,5,9),true,(351121/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(6139/20000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(302847/1000000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state27.contains) = true := by decide +kernel
  intro e he
  exact hb28 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmlppStage0
