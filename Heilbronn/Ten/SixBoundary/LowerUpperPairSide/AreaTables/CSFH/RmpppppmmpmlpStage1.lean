module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpppppmmpmLp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmlpStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(153/500)), ((21139/200000),(72207/125000)), ((651099/1000000),(881577/1000000)), ((21201/40000),(907/1000)), ((651099/1000000),(881577/1000000)), ((813863/1000000),(1)), ((21133/200000),(140679/250000)), ((128101/500000),(774649/1000000)), ((164127/500000),(788577/1000000)), ((212863/1000000),(65741/100000)), ((180667/1000000),(579557/1000000)), ((233949/500000),(445099/500000)), ((799743/1000000),(1)), ((119863/1000000),(549703/1000000))]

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
   Bracket.fact (5,8,9) false, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true, Bracket.fact (0,2,6) true,
   Bracket.fact (2,4,6) true, Bracket.fact (3,5,7) true, Bracket.fact (4,6,9) true,
   Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true, Bracket.fact (2,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (0,3,6) true, Bracket.fact (1,4,6) true,
   Bracket.fact (0,6,7) false, Bracket.fact (0,6,9) false, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(398975719/500000000)⟩, ⟨areaIndex (3,5,9),false,(805760901/1000000000)⟩, ⟨areaIndex (2,5,9),false,(706812073597/1000000000000)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(939447793/1000000000)⟩, ⟨areaIndex (1,8,9),false,(393561076777/500000000000)⟩,
   ⟨areaIndex (1,5,9),false,(190481171717/200000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,8),false,(75637148809/100000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(6052272449/10000000000)⟩, ⟨areaIndex (0,8,9),false,(154067/200000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(835827777/1000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(137394783913/250000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,2,5),true,(330669091437/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(651099/1000000)⟩, ⟨areaIndex (0,1,9),true,(95859595209/1000000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (706812073597/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (393561076777/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (190481171717/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (75637148809/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (154067/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (137394783913/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (95859595209/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,4,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,2,3,6⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 4 3 5 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 7 0 5 8 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 4 7 0 1 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 5 9 0 3 4 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 8 0 2 5 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 7 8 1 2 4 5

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,3,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (3,5,8,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def terms21 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,1,3) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,2,4) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,3,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,4,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,5,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (2,8,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (3,5,7) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (3,5,9) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (4,5,7) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 1 7 2 3 5 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 5 8 1 3 4 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 7 9 2 3 4 5

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (1,3,5,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def terms39 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation40 : Relation := .fan (0,5,7) 6

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (1,3,5) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 2 7 0 1 3 5

def clause42 : Clause := [(relation42.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 41, 27],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[69, 46, 64, 56, 19],⟨areaIndex (1,2,5),true,(177861/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[66, 43, 65, 45, 5],⟨areaIndex (0,2,8),true,(34667/200000)⟩⟩, .regular ⟨.polynomial 3,[67, 42, 0, 47, 2],⟨areaIndex (0,2,7),true,(27557/250000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 50, 58, 51, 6],⟨areaIndex (1,2,3),true,(28679/250000)⟩⟩, .regular ⟨.polynomial 5,[53, 45, 51, 50, 9],⟨areaIndex (2,4,9),true,(103871/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[73, 42, 68, 59, 15],⟨areaIndex (0,3,4),true,(27719/125000)⟩⟩, .regular ⟨.polynomial 7,[2, 39, 59, 54, 16],⟨areaIndex (2,3,7),true,(48753/500000)⟩⟩,
   .regular ⟨.polynomial 8,[70, 50, 67, 55, 25],⟨areaIndex (3,5,6),true,(41591/250000)⟩⟩, .regular ⟨.polynomial 9,[71, 30, 67, 40, 10],⟨areaIndex (0,5,8),true,(160201/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[55, 31, 50, 37, 10],⟨areaIndex (2,5,8),true,(113401/1000000)⟩⟩, .regular ⟨.polynomial 11,[76, 51, 69, 65, 17],⟨areaIndex (0,2,9),true,(11981/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(11981/125000)⟩, ⟨areaIndex (2,5,8),true,(113401/1000000)⟩, ⟨areaIndex (0,5,8),true,(160201/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(41591/250000)⟩, ⟨areaIndex (2,3,7),true,(48753/500000)⟩, ⟨areaIndex (0,3,4),true,(27719/125000)⟩,
   ⟨areaIndex (2,4,9),true,(103871/1000000)⟩, ⟨areaIndex (1,2,3),true,(28679/250000)⟩, ⟨areaIndex (0,2,7),true,(27557/250000)⟩,
   ⟨areaIndex (0,2,8),true,(34667/200000)⟩, ⟨areaIndex (1,2,5),true,(177861/1000000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[43, 6, 33, 60, 42, 55, 15],⟨areaIndex (3,8,9),true,(111747/1000000)⟩⟩, .regular ⟨.polynomial 13,[3, 51, 34, 9, 71, 52, 24],⟨areaIndex (2,5,7),true,(7277/62500)⟩⟩,
   .regular ⟨.polynomial 14,[81, 42, 76, 64, 80, 49, 23],⟨areaIndex (0,4,7),true,(152531/1000000)⟩⟩, .regular ⟨.polynomial 15,[8, 36, 49, 73, 75, 45, 15],⟨areaIndex (0,3,8),true,(69623/500000)⟩⟩,
   .regular ⟨.polynomial 16,[79, 36, 74, 55, 4, 39, 18],⟨areaIndex (0,7,8),true,(147433/1000000)⟩⟩, .regular ⟨.polynomial 17,[72, 40, 68, 56, 15, 43, 20],⟨areaIndex (1,7,8),true,(26543/250000)⟩⟩,
   .regular ⟨.polynomial 18,[78, 8, 45],⟨areaIndex (0,4,5),true,(346201/1000000)⟩⟩, .regular ⟨.polynomial 19,[11, 58, 48],⟨areaIndex (2,3,8),true,(141753/500000)⟩⟩,
   .regular ⟨.polynomial 20,[51, 7, 41],⟨areaIndex (3,5,9),true,(297747/1000000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (0,2,5),true,(346201/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[58],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 22,[70],⟨areaIndex (3,4,5),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(346201/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(297747/1000000)⟩, ⟨areaIndex (2,3,8),true,(141753/500000)⟩, ⟨areaIndex (0,4,5),true,(346201/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(26543/250000)⟩, ⟨areaIndex (0,7,8),true,(147433/1000000)⟩, ⟨areaIndex (0,3,8),true,(69623/500000)⟩,
   ⟨areaIndex (0,4,7),true,(152531/1000000)⟩, ⟨areaIndex (2,5,7),true,(7277/62500)⟩, ⟨areaIndex (3,8,9),true,(111747/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[69],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[44, 17, 86, 21, 85, 68, 59],⟨areaIndex (4,7,8),true,(22739/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, true⟩,[42, 57, 16, 10, 41, 38],⟨areaIndex (0,8,9),false,(77021/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[41, 54, 17, 87, 88, 62, 59],⟨areaIndex (3,7,8),true,(115293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[41, 53, 84, 13, 96, 83, 82],⟨areaIndex (1,2,7),true,(112653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[2, 49, 85, 12, 22, 63, 62],⟨areaIndex (3,4,7),true,(54273/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,3,5, true⟩,[40, 0, 80, 82, 39, 66],⟨areaIndex (3,5,7),false,(671579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,4,5, true⟩,[41, 1, 81, 83, 38, 7],⟨areaIndex (4,5,7),false,(657669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[40, 4, 14, 84, 86, 78, 69],⟨areaIndex (2,7,9),true,(115869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[38, 53, 82, 15, 86, 67, 66],⟨areaIndex (3,4,7),true,(3593/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[11, 65, 23, 14, 102, 101, 100],⟨areaIndex (0,1,8),true,(23251/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[12, 66, 24, 15, 12],⟨areaIndex (2,3,8),false,(700599/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(700599/1000000)⟩, ⟨areaIndex (0,1,8),true,(23251/200000)⟩, ⟨areaIndex (3,4,7),true,(3593/31250)⟩,
   ⟨areaIndex (2,7,9),true,(115869/1000000)⟩, ⟨areaIndex (4,5,7),false,(657669/1000000)⟩, ⟨areaIndex (3,5,7),false,(671579/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(54273/500000)⟩, ⟨areaIndex (1,2,7),true,(112653/1000000)⟩, ⟨areaIndex (3,7,8),true,(115293/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(77021/100000)⟩, ⟨areaIndex (4,7,8),true,(22739/200000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[13, 67, 25, 16, 84, 39],⟨areaIndex (2,4,8),false,(166539/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[1, 9, 76, 29, 105, 104, 2],⟨areaIndex (0,1,7),true,(60463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[41, 66, 24, 82, 102, 16],⟨areaIndex (0,2,7),true,(122513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[42, 67, 25, 83, 85, 72, 18],⟨areaIndex (3,7,9),true,(114599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[43, 67, 29, 83, 15, 16],⟨areaIndex (3,4,8),false,(133319/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[44, 68, 30, 84, 87, 74, 20],⟨areaIndex (3,8,9),true,(157797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[5, 16, 81, 86, 17, 1],⟨areaIndex (3,4,7),false,(128893/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[12, 66, 15, 74, 110, 109, 5],⟨areaIndex (0,1,8),true,(1916/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[45, 65, 2, 75, 59, 56],⟨areaIndex (0,8,9),false,(767819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[46, 66, 3, 76, 22, 91],⟨areaIndex (2,3,8),false,(686897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[47, 67, 4, 77, 94, 49, 40],⟨areaIndex (2,4,8),false,(652419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[15, 70, 21, 74, 111, 25, 8],⟨areaIndex (0,2,8),true,(235929/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(235929/1000000)⟩, ⟨areaIndex (2,4,8),false,(652419/1000000)⟩, ⟨areaIndex (2,3,8),false,(686897/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(767819/1000000)⟩, ⟨areaIndex (0,1,8),true,(1916/15625)⟩, ⟨areaIndex (3,4,7),false,(128893/500000)⟩,
   ⟨areaIndex (3,8,9),true,(157797/1000000)⟩, ⟨areaIndex (3,4,8),false,(133319/500000)⟩, ⟨areaIndex (3,7,9),true,(114599/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(122513/1000000)⟩, ⟨areaIndex (0,1,7),true,(60463/500000)⟩, ⟨areaIndex (2,4,8),false,(166539/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[16, 71, 22, 75, 24, 5],⟨areaIndex (3,4,8),false,(31989/125000)⟩⟩, .regular ⟨.polynomial 24,[31, 72],⟨areaIndex (1,3,5),true,(353011/500000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 111, 102],⟨areaIndex (0,1,3),true,(153463/500000)⟩⟩, .regular ⟨.polynomial 26,[22, 101, 95],⟨areaIndex (1,2,4),true,(298653/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[104, 102, 18],⟨areaIndex (1,3,4),true,(18811/62500)⟩⟩, .regular ⟨.polynomial 28,[97, 92, 27],⟨areaIndex (2,4,8),true,(59939/200000)⟩⟩,
   .regular ⟨.polynomial 29,[40, 21, 76],⟨areaIndex (2,5,9),true,(325301/1000000)⟩⟩, .regular ⟨.polynomial 30,[94, 22, 75],⟨areaIndex (2,8,9),true,(301869/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[87, 28, 79],⟨areaIndex (3,5,7),true,(301293/1000000)⟩⟩, .regular ⟨.polynomial 32,[88, 15, 78],⟨areaIndex (3,5,9),true,(343797/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[85, 32, 81],⟨areaIndex (4,5,7),true,(59939/200000)⟩⟩, .regular ⟨.polynomial 1,[127, 104, 37, 7, 77],⟨areaIndex (1,2,5),true,(95247/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(95247/500000)⟩, ⟨areaIndex (4,5,7),true,(59939/200000)⟩, ⟨areaIndex (3,5,9),true,(343797/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(301293/1000000)⟩, ⟨areaIndex (2,8,9),true,(301869/1000000)⟩, ⟨areaIndex (2,5,9),true,(325301/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(59939/200000)⟩, ⟨areaIndex (1,3,4),true,(18811/62500)⟩, ⟨areaIndex (1,2,4),true,(298653/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(153463/500000)⟩, ⟨areaIndex (1,3,5),true,(353011/500000)⟩, ⟨areaIndex (3,4,8),false,(31989/125000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 3,[124, 99, 12, 104, 13],⟨areaIndex (0,2,7),true,(63221/500000)⟩⟩, .regular ⟨.polynomial 4,[1, 107, 115, 108, 63],⟨areaIndex (1,2,3),true,(58189/500000)⟩⟩,
   .regular ⟨.polynomial 5,[110, 7, 108, 107, 39],⟨areaIndex (2,4,9),true,(3551/31250)⟩⟩, .regular ⟨.polynomial 7,[1, 6, 115, 110, 72],⟨areaIndex (2,3,7),true,(50297/500000)⟩⟩,
   .regular ⟨.polynomial 10,[109, 85, 9, 91, 64],⟨areaIndex (2,5,8),true,(118797/1000000)⟩⟩, .regular ⟨.polynomial 34,[117, 6, 115, 8, 22],⟨areaIndex (1,5,7),true,(43363/200000)⟩⟩,
   .regular ⟨.polynomial 11,[131, 11, 124, 120, 72],⟨areaIndex (0,2,9),true,(25127/250000)⟩⟩, .regular ⟨.polynomial 35,[9, 38, 12, 119, 113, 1, 44],⟨areaIndex (1,7,9),true,(98287/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[58, 35, 89, 7, 126, 107, 23],⟨areaIndex (2,5,7),true,(123549/1000000)⟩⟩, .regular ⟨.polynomial 14,[18, 10, 131, 119, 135, 35, 78],⟨areaIndex (0,4,7),true,(84439/500000)⟩⟩,
   .regular ⟨.polynomial 36,[17, 93, 120, 101, 122, 97, 27],⟨areaIndex (1,5,8),true,(175683/1000000)⟩⟩, .regular ⟨.polynomial 17,[19, 94, 122, 110, 11, 45, 74],⟨areaIndex (1,7,8),true,(114049/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(114049/1000000)⟩, ⟨areaIndex (1,5,8),true,(175683/1000000)⟩, ⟨areaIndex (0,4,7),true,(84439/500000)⟩,
   ⟨areaIndex (2,5,7),true,(123549/1000000)⟩, ⟨areaIndex (1,7,9),true,(98287/1000000)⟩, ⟨areaIndex (0,2,9),true,(25127/250000)⟩,
   ⟨areaIndex (1,5,7),true,(43363/200000)⟩, ⟨areaIndex (2,5,8),true,(118797/1000000)⟩, ⟨areaIndex (2,3,7),true,(50297/500000)⟩,
   ⟨areaIndex (2,4,9),true,(3551/31250)⟩, ⟨areaIndex (1,2,3),true,(58189/500000)⟩, ⟨areaIndex (0,2,7),true,(63221/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 37,[120, 94, 108, 39, 117, 32, 49],⟨areaIndex (4,7,9),true,(111709/1000000)⟩⟩, .regular ⟨.polynomial 38,[82, 2, 104],⟨areaIndex (1,3,8),false,(45093/62500)⟩⟩,
   .regular ⟨.polynomial 19,[10, 113, 46],⟨areaIndex (2,3,8),true,(308887/1000000)⟩⟩, .support 39 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [23, 85] ⟨areaIndex (1,2,3),true,(121963/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[95, 12, 137, 15, 136, 22, 110],⟨areaIndex (4,7,8),true,(57999/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[91, 104, 67, 137, 138, 43, 20],⟨areaIndex (3,7,8),true,(122503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[91, 5, 134, 8, 146, 26, 132],⟨areaIndex (1,2,7),true,(11473/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[88, 22, 13, 131, 3, 126],⟨areaIndex (2,3,7),true,(51147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[6, 2, 8, 132, 134, 126, 24],⟨areaIndex (2,7,9),true,(119923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[86, 101, 13, 9, 28, 115, 114],⟨areaIndex (3,4,7),true,(29393/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[59, 113, 17, 7, 15, 97, 94],⟨areaIndex (0,8,9),false,(153481/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[37, 5, 122, 3, 151, 32, 39],⟨areaIndex (0,1,7),true,(1011/8000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(1011/8000)⟩, ⟨areaIndex (0,8,9),false,(153481/200000)⟩, ⟨areaIndex (3,4,7),true,(29393/250000)⟩,
   ⟨areaIndex (2,7,9),true,(119923/1000000)⟩, ⟨areaIndex (2,3,7),true,(51147/500000)⟩, ⟨areaIndex (1,2,7),true,(11473/100000)⟩,
   ⟨areaIndex (3,7,8),true,(122503/1000000)⟩, ⟨areaIndex (4,7,8),true,(57999/500000)⟩, ⟨areaIndex (1,2,3),true,(121963/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(308887/1000000)⟩, ⟨areaIndex (1,3,8),false,(45093/62500)⟩, ⟨areaIndex (4,7,9),true,(111709/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[38, 6, 123, 4, 24, 34, 13],⟨areaIndex (1,5,7),true,(250127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[39, 7, 124, 5, 127, 76, 109],⟨areaIndex (5,6,7),true,(25733/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[89, 27, 17, 130, 63, 122],⟨areaIndex (3,5,7),false,(671173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[90, 28, 18, 131, 133, 120, 29],⟨areaIndex (3,7,9),true,(119457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[91, 115, 23, 34, 134, 121, 30],⟨areaIndex (3,8,9),true,(178259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[42, 12, 128, 133, 64, 40],⟨areaIndex (3,4,7),false,(255241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 113, 12, 121, 39, 156, 6],⟨areaIndex (0,1,8),true,(63633/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[92, 112, 2, 122, 139, 94, 28],⟨areaIndex (2,4,8),false,(651293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[60, 115, 15, 119, 68, 2],⟨areaIndex (3,4,8),false,(3993/15625)⟩⟩, .regular ⟨.polynomial 24,[21, 116],⟨areaIndex (1,3,5),true,(713899/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 155, 146],⟨areaIndex (0,1,3),true,(2499/8000)⟩⟩, .regular ⟨.polynomial 40,[154, 152, 9],⟨areaIndex (0,5,7),true,(72233/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(72233/250000)⟩, ⟨areaIndex (0,1,3),true,(2499/8000)⟩, ⟨areaIndex (1,3,5),true,(713899/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(3993/15625)⟩, ⟨areaIndex (2,4,8),false,(651293/1000000)⟩, ⟨areaIndex (0,1,8),true,(63633/500000)⟩,
   ⟨areaIndex (3,4,7),false,(255241/1000000)⟩, ⟨areaIndex (3,8,9),true,(178259/1000000)⟩, ⟨areaIndex (3,7,9),true,(119457/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(671173/1000000)⟩, ⟨areaIndex (5,6,7),true,(25733/250000)⟩, ⟨areaIndex (1,5,7),true,(250127/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[17, 146, 140],⟨areaIndex (1,2,4),true,(30073/100000)⟩⟩, .regular ⟨.polynomial 27,[149, 147, 15],⟨areaIndex (1,3,4),true,(75893/250000)⟩⟩,
   .regular ⟨.polynomial 41,[107, 150, 13],⟨areaIndex (3,5,7),false,(161761/250000)⟩⟩, .regular ⟨.polynomial 28,[143, 138, 22],⟨areaIndex (2,4,8),true,(150999/500000)⟩⟩,
   .regular ⟨.polynomial 29,[31, 19, 122],⟨areaIndex (2,5,9),true,(42059/125000)⟩⟩, .regular ⟨.polynomial 30,[140, 20, 121],⟨areaIndex (2,8,9),true,(305923/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[133, 24, 125],⟨areaIndex (3,5,7),true,(308503/1000000)⟩⟩, .regular ⟨.polynomial 32,[134, 14, 124],⟨areaIndex (3,5,9),true,(364259/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[131, 27, 127],⟨areaIndex (4,5,7),true,(150999/500000)⟩⟩, .regular ⟨.polynomial 1,[173, 150, 83, 8, 123],⟨areaIndex (1,2,5),true,(19131/100000)⟩⟩,
   .regular ⟨.polynomial 5,[154, 5, 152, 151, 83],⟨areaIndex (2,4,9),true,(115091/1000000)⟩⟩, .regular ⟨.polynomial 7,[31, 4, 159, 154, 116],⟨areaIndex (2,3,7),true,(51591/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(51591/500000)⟩, ⟨areaIndex (2,4,9),true,(115091/1000000)⟩, ⟨areaIndex (1,2,5),true,(19131/100000)⟩,
   ⟨areaIndex (4,5,7),true,(150999/500000)⟩, ⟨areaIndex (3,5,9),true,(364259/1000000)⟩, ⟨areaIndex (3,5,7),true,(308503/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(305923/1000000)⟩, ⟨areaIndex (2,5,9),true,(42059/125000)⟩, ⟨areaIndex (2,4,8),true,(150999/500000)⟩,
   ⟨areaIndex (3,5,7),false,(161761/250000)⟩, ⟨areaIndex (1,3,4),true,(75893/250000)⟩, ⟨areaIndex (1,2,4),true,(30073/100000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 10,[153, 129, 7, 135, 108],⟨areaIndex (2,5,8),true,(120099/1000000)⟩⟩, .regular ⟨.polynomial 11,[174, 8, 167, 163, 115],⟨areaIndex (0,2,9),true,(101633/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 31, 9, 162, 156, 25, 87],⟨areaIndex (1,7,9),true,(106223/1000000)⟩⟩, .regular ⟨.polynomial 42,[16, 42, 173, 32, 177, 3, 120],⟨areaIndex (0,2,7),true,(3227/25000)⟩⟩,
   .regular ⟨.polynomial 13,[102, 31, 133, 0, 170, 151, 29],⟨areaIndex (2,5,7),true,(124781/1000000)⟩⟩, .regular ⟨.polynomial 14,[18, 8, 175, 163, 179, 31, 122],⟨areaIndex (0,4,7),true,(85749/500000)⟩⟩,
   .regular ⟨.polynomial 36,[16, 137, 164, 145, 166, 141, 24],⟨areaIndex (1,5,8),true,(178381/1000000)⟩⟩, .regular ⟨.polynomial 37,[163, 137, 151, 34, 160, 27, 92],⟨areaIndex (4,7,9),true,(57921/500000)⟩⟩,
   .regular ⟨.polynomial 38,[125, 1, 147],⟨areaIndex (1,3,8),false,(71879/100000)⟩⟩, .regular ⟨.polynomial 19,[9, 156, 39],⟨areaIndex (2,3,8),true,(63737/200000)⟩⟩,
   .support 39 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [21, 128] ⟨areaIndex (1,2,3),true,(30703/250000)⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[138, 11, 180, 7, 179, 19, 153],⟨areaIndex (4,7,8),true,(58127/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(58127/500000)⟩, ⟨areaIndex (1,2,3),true,(30703/250000)⟩, ⟨areaIndex (2,3,8),true,(63737/200000)⟩,
   ⟨areaIndex (1,3,8),false,(71879/100000)⟩, ⟨areaIndex (4,7,9),true,(57921/500000)⟩, ⟨areaIndex (1,5,8),true,(178381/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(85749/500000)⟩, ⟨areaIndex (2,5,7),true,(124781/1000000)⟩, ⟨areaIndex (0,2,7),true,(3227/25000)⟩,
   ⟨areaIndex (1,7,9),true,(106223/1000000)⟩, ⟨areaIndex (0,2,9),true,(101633/1000000)⟩, ⟨areaIndex (2,5,8),true,(120099/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[134, 147, 110, 180, 36, 170, 35],⟨areaIndex (1,7,8),true,(115833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[135, 148, 111, 181, 182, 39, 18],⟨areaIndex (3,7,8),true,(123903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[135, 6, 178, 8, 190, 25, 176],⟨areaIndex (1,2,7),true,(114949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[132, 20, 38, 175, 4, 170],⟨areaIndex (2,3,7),true,(51723/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 2, 3, 176, 178, 170, 22],⟨areaIndex (2,7,9),true,(30137/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[130, 145, 14, 4, 27, 159, 158],⟨areaIndex (3,4,7),true,(117879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[103, 157, 17, 8, 16, 141, 138],⟨areaIndex (0,8,9),false,(191789/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[81, 5, 166, 3, 195, 32, 36],⟨areaIndex (0,1,7),true,(127861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[82, 6, 167, 4, 22, 34, 13],⟨areaIndex (1,5,7),true,(253217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[132, 24, 16, 173, 175, 162, 25],⟨areaIndex (3,7,9),true,(24323/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[133, 157, 21, 30, 176, 163, 26],⟨areaIndex (3,8,9),true,(46481/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[39, 11, 170, 175, 106, 38],⟨areaIndex (3,4,7),false,(127551/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(127551/500000)⟩, ⟨areaIndex (3,8,9),true,(46481/250000)⟩, ⟨areaIndex (3,7,9),true,(24323/200000)⟩,
   ⟨areaIndex (1,5,7),true,(253217/1000000)⟩, ⟨areaIndex (0,1,7),true,(127861/1000000)⟩, ⟨areaIndex (0,8,9),false,(191789/250000)⟩,
   ⟨areaIndex (3,4,7),true,(117879/1000000)⟩, ⟨areaIndex (2,7,9),true,(30137/250000)⟩, ⟨areaIndex (2,3,7),true,(51723/500000)⟩,
   ⟨areaIndex (1,2,7),true,(114949/1000000)⟩, ⟨areaIndex (3,7,8),true,(123903/1000000)⟩, ⟨areaIndex (1,7,8),true,(115833/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[33, 155, 10, 163, 37, 198, 4],⟨areaIndex (0,1,8),true,(129541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[34, 156, 11, 164, 109, 1],⟨areaIndex (3,4,8),false,(254703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[135, 155, 3, 165, 182, 137, 27],⟨areaIndex (2,4,8),false,(162781/250000)⟩⟩, .regular ⟨.polynomial 24,[14, 158],⟨areaIndex (1,3,5),true,(715683/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 197, 188],⟨areaIndex (0,1,3),true,(313861/1000000)⟩⟩, .regular ⟨.polynomial 26,[14, 187, 181],⟨areaIndex (1,2,4),true,(300949/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[190, 188, 12],⟨areaIndex (1,3,4),true,(303879/1000000)⟩⟩, .regular ⟨.polynomial 41,[148, 191, 10],⟨areaIndex (3,5,7),false,(321977/500000)⟩⟩,
   .regular ⟨.polynomial 28,[184, 179, 20],⟨areaIndex (2,4,8),true,(151127/500000)⟩⟩, .regular ⟨.polynomial 29,[28, 16, 163],⟨areaIndex (2,5,9),true,(338329/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[181, 17, 162],⟨areaIndex (2,8,9),true,(76637/250000)⟩⟩, .regular ⟨.polynomial 31,[174, 21, 166],⟨areaIndex (3,5,7),true,(309903/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(309903/1000000)⟩, ⟨areaIndex (2,8,9),true,(76637/250000)⟩, ⟨areaIndex (2,5,9),true,(338329/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(151127/500000)⟩, ⟨areaIndex (3,5,7),false,(321977/500000)⟩, ⟨areaIndex (1,3,4),true,(303879/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(300949/1000000)⟩, ⟨areaIndex (0,1,3),true,(313861/1000000)⟩, ⟨areaIndex (1,3,5),true,(715683/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(162781/250000)⟩, ⟨areaIndex (3,4,8),false,(254703/1000000)⟩, ⟨areaIndex (0,1,8),true,(129541/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 32,[175, 13, 165],⟨areaIndex (3,5,9),true,(92981/250000)⟩⟩, .regular ⟨.polynomial 33,[172, 25, 168],⟨areaIndex (4,5,7),true,(151127/500000)⟩⟩,
   .regular ⟨.polynomial 1,[214, 191, 124, 8, 164],⟨areaIndex (1,2,5),true,(47849/250000)⟩⟩, .regular ⟨.polynomial 5,[195, 5, 193, 192, 124],⟨areaIndex (2,4,9),true,(115333/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[29, 4, 200, 195, 157],⟨areaIndex (2,3,7),true,(5181/50000)⟩⟩, .regular ⟨.polynomial 10,[194, 170, 7, 176, 149],⟨areaIndex (2,5,8),true,(30079/250000)⟩⟩,
   .regular ⟨.polynomial 11,[215, 8, 208, 204, 156],⟨areaIndex (0,2,9),true,(5091/50000)⟩⟩, .regular ⟨.polynomial 35,[6, 28, 9, 203, 197, 22, 128],⟨areaIndex (1,7,9),true,(10779/100000)⟩⟩,
   .regular ⟨.polynomial 42,[15, 39, 214, 29, 218, 3, 161],⟨areaIndex (0,2,7),true,(129851/1000000)⟩⟩, .regular ⟨.polynomial 13,[143, 28, 174, 0, 211, 192, 26],⟨areaIndex (2,5,7),true,(62523/500000)⟩⟩,
   .regular ⟨.polynomial 14,[17, 8, 216, 204, 220, 28, 163],⟨areaIndex (0,4,7),true,(172061/1000000)⟩⟩, .regular ⟨.polynomial 36,[16, 178, 205, 186, 207, 182, 23],⟨areaIndex (1,5,8),true,(17859/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(17859/100000)⟩, ⟨areaIndex (0,4,7),true,(172061/1000000)⟩, ⟨areaIndex (2,5,7),true,(62523/500000)⟩,
   ⟨areaIndex (0,2,7),true,(129851/1000000)⟩, ⟨areaIndex (1,7,9),true,(10779/100000)⟩, ⟨areaIndex (0,2,9),true,(5091/50000)⟩,
   ⟨areaIndex (2,5,8),true,(30079/250000)⟩, ⟨areaIndex (2,3,7),true,(5181/50000)⟩, ⟨areaIndex (2,4,9),true,(115333/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(47849/250000)⟩, ⟨areaIndex (4,5,7),true,(151127/500000)⟩, ⟨areaIndex (3,5,9),true,(92981/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 37,[204, 178, 192, 31, 201, 26, 133],⟨areaIndex (4,7,9),true,(58779/500000)⟩⟩, .regular ⟨.polynomial 38,[166, 1, 188],⟨areaIndex (1,3,8),false,(718581/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[9, 197, 36],⟨areaIndex (2,3,8),true,(320523/1000000)⟩⟩, .support 39 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [21, 169] ⟨areaIndex (1,2,3),true,(122901/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[179, 11, 221, 7, 220, 19, 194],⟨areaIndex (4,7,8),true,(116283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[175, 188, 151, 221, 33, 211, 32],⟨areaIndex (1,7,8),true,(116381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[176, 189, 152, 222, 223, 36, 18],⟨areaIndex (3,7,8),true,(62067/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[176, 6, 219, 8, 231, 25, 217],⟨areaIndex (1,2,7),true,(114973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[173, 20, 35, 216, 4, 211],⟨areaIndex (2,3,7),true,(3239/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 2, 3, 217, 219, 211, 22],⟨areaIndex (2,7,9),true,(120637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[171, 186, 14, 4, 27, 200, 199],⟨areaIndex (3,4,7),true,(23583/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[144, 198, 17, 8, 16, 182, 179],⟨areaIndex (0,8,9),false,(153423/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(153423/200000)⟩, ⟨areaIndex (3,4,7),true,(23583/200000)⟩, ⟨areaIndex (2,7,9),true,(120637/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(3239/31250)⟩, ⟨areaIndex (1,2,7),true,(114973/1000000)⟩, ⟨areaIndex (3,7,8),true,(62067/500000)⟩,
   ⟨areaIndex (1,7,8),true,(116381/1000000)⟩, ⟨areaIndex (4,7,8),true,(116283/1000000)⟩, ⟨areaIndex (1,2,3),true,(122901/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(320523/1000000)⟩, ⟨areaIndex (1,3,8),false,(718581/1000000)⟩, ⟨areaIndex (4,7,9),true,(58779/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[122, 5, 207, 3, 236, 31, 35],⟨areaIndex (0,1,7),true,(4013/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[123, 6, 208, 4, 22, 33, 13],⟨areaIndex (1,5,7),true,(126811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[173, 24, 16, 214, 216, 203, 25],⟨areaIndex (3,7,9),true,(15303/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[174, 198, 21, 30, 217, 204, 26],⟨areaIndex (3,8,9),true,(18863/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[37, 11, 211, 216, 147, 38],⟨areaIndex (3,4,7),false,(31871/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[33, 196, 10, 204, 36, 239, 4],⟨areaIndex (0,1,8),true,(130011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[34, 197, 11, 205, 150, 1],⟨areaIndex (3,4,8),false,(127219/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[176, 196, 3, 206, 223, 178, 27],⟨areaIndex (2,4,8),false,(81387/125000)⟩⟩,
   .regular ⟨.polynomial 24,[14, 199],⟨areaIndex (1,3,5),true,(716231/1000000)⟩⟩, .regular ⟨.polynomial 25,[8, 238, 229],⟨areaIndex (0,1,3),true,(19651/62500)⟩⟩,
   .regular ⟨.polynomial 26,[14, 228, 222],⟨areaIndex (1,2,4),true,(300973/1000000)⟩⟩, .regular ⟨.polynomial 27,[231, 229, 12],⟨areaIndex (1,3,4),true,(60783/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(60783/200000)⟩, ⟨areaIndex (1,2,4),true,(300973/1000000)⟩, ⟨areaIndex (0,1,3),true,(19651/62500)⟩,
   ⟨areaIndex (1,3,5),true,(716231/1000000)⟩, ⟨areaIndex (2,4,8),false,(81387/125000)⟩, ⟨areaIndex (3,4,8),false,(127219/500000)⟩,
   ⟨areaIndex (0,1,8),true,(130011/1000000)⟩, ⟨areaIndex (3,4,7),false,(31871/125000)⟩, ⟨areaIndex (3,8,9),true,(18863/100000)⟩,
   ⟨areaIndex (3,7,9),true,(15303/125000)⟩, ⟨areaIndex (1,5,7),true,(126811/500000)⟩, ⟨areaIndex (0,1,7),true,(4013/31250)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 28,[224, 219, 19],⟨areaIndex (2,4,8),true,(302283/1000000)⟩⟩, .regular ⟨.polynomial 29,[27, 15, 203],⟨areaIndex (2,5,9),true,(338683/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[221, 16, 202],⟨areaIndex (2,8,9),true,(306637/1000000)⟩⟩, .regular ⟨.polynomial 31,[214, 20, 206],⟨areaIndex (3,5,7),true,(155067/500000)⟩⟩,
   .regular ⟨.polynomial 32,[215, 12, 205],⟨areaIndex (3,5,9),true,(37463/100000)⟩⟩, .regular ⟨.polynomial 33,[212, 24, 208],⟨areaIndex (4,5,7),true,(302283/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[254, 231, 164, 7, 204],⟨areaIndex (1,2,5),true,(95703/500000)⟩⟩, .regular ⟨.polynomial 7,[27, 3, 239, 234, 196],⟨areaIndex (2,3,7),true,(25919/250000)⟩⟩,
   .regular ⟨.polynomial 10,[233, 209, 6, 215, 188],⟨areaIndex (2,5,8),true,(120357/1000000)⟩⟩, .regular ⟨.polynomial 11,[254, 7, 247, 243, 195],⟨areaIndex (0,2,9),true,(20371/200000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 26, 8, 242, 236, 20, 167],⟨areaIndex (1,7,9),true,(108221/1000000)⟩⟩, .regular ⟨.polynomial 42,[13, 37, 253, 27, 257, 3, 200],⟨areaIndex (0,2,7),true,(130027/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(130027/1000000)⟩, ⟨areaIndex (1,7,9),true,(108221/1000000)⟩, ⟨areaIndex (0,2,9),true,(20371/200000)⟩,
   ⟨areaIndex (2,5,8),true,(120357/1000000)⟩, ⟨areaIndex (2,3,7),true,(25919/250000)⟩, ⟨areaIndex (1,2,5),true,(95703/500000)⟩,
   ⟨areaIndex (4,5,7),true,(302283/1000000)⟩, ⟨areaIndex (3,5,9),true,(37463/100000)⟩, ⟨areaIndex (3,5,7),true,(155067/500000)⟩,
   ⟨areaIndex (2,8,9),true,(306637/1000000)⟩, ⟨areaIndex (2,5,9),true,(338683/1000000)⟩, ⟨areaIndex (2,4,8),true,(302283/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 13,[182, 26, 213, 0, 250, 231, 24],⟨areaIndex (2,5,7),true,(31273/250000)⟩⟩, .regular ⟨.polynomial 14,[15, 7, 255, 243, 259, 26, 202],⟨areaIndex (0,4,7),true,(172243/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 217, 244, 225, 246, 221, 21],⟨areaIndex (1,5,8),true,(178697/1000000)⟩⟩, .regular ⟨.polynomial 37,[243, 217, 231, 29, 240, 24, 172],⟨areaIndex (4,7,9),true,(59093/500000)⟩⟩,
   .regular ⟨.polynomial 38,[205, 1, 227],⟨areaIndex (1,3,8),false,(359237/500000)⟩⟩, .regular ⟨.polynomial 19,[9, 236, 34],⟨areaIndex (2,3,8),true,(32081/100000)⟩⟩,
   .support 39 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [19, 208] ⟨areaIndex (1,2,3),true,(122911/1000000)⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[218, 11, 260, 7, 259, 18, 233],⟨areaIndex (4,7,8),true,(58143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[214, 227, 190, 260, 31, 250, 30],⟨areaIndex (1,7,8),true,(116497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[215, 228, 191, 261, 262, 34, 17],⟨areaIndex (3,7,8),true,(124169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[215, 6, 258, 8, 270, 23, 256],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[212, 19, 33, 255, 4, 250],⟨areaIndex (2,3,7),true,(324/3125)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(324/3125)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (3,7,8),true,(124169/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(116497/1000000)⟩, ⟨areaIndex (4,7,8),true,(58143/500000)⟩, ⟨areaIndex (1,2,3),true,(122911/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(32081/100000)⟩, ⟨areaIndex (1,3,8),false,(359237/500000)⟩, ⟨areaIndex (4,7,9),true,(59093/500000)⟩,
   ⟨areaIndex (1,5,8),true,(178697/1000000)⟩, ⟨areaIndex (0,4,7),true,(172243/1000000)⟩, ⟨areaIndex (2,5,7),true,(31273/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 2, 3, 256, 258, 250, 21],⟨areaIndex (2,7,9),true,(120653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[210, 225, 14, 4, 25, 239, 238],⟨areaIndex (3,4,7),true,(737/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[183, 237, 17, 8, 16, 221, 218],⟨areaIndex (0,8,9),false,(767107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[161, 5, 246, 3, 275, 29, 33],⟨areaIndex (0,1,7),true,(32141/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[162, 6, 247, 4, 21, 31, 13],⟨areaIndex (1,5,7),true,(253771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[212, 236, 20, 28, 255, 242, 24],⟨areaIndex (3,8,9),true,(189567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[34, 10, 249, 254, 185, 35],⟨areaIndex (3,4,7),false,(15933/62500)⟩⟩, .regular ⟨.polynomial 25,[3, 272, 263],⟨areaIndex (0,1,3),true,(78641/250000)⟩⟩,
   .regular ⟨.polynomial 27,[264, 262, 6],⟨areaIndex (1,3,4),true,(3799/12500)⟩⟩, .regular ⟨.polynomial 28,[257, 252, 13],⟨areaIndex (2,4,8),true,(151143/500000)⟩⟩,
   .regular ⟨.polynomial 29,[21, 9, 236],⟨areaIndex (2,5,9),true,(67749/200000)⟩⟩, .regular ⟨.polynomial 30,[254, 10, 235],⟨areaIndex (2,8,9),true,(306653/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(306653/1000000)⟩, ⟨areaIndex (2,5,9),true,(67749/200000)⟩, ⟨areaIndex (2,4,8),true,(151143/500000)⟩,
   ⟨areaIndex (1,3,4),true,(3799/12500)⟩, ⟨areaIndex (0,1,3),true,(78641/250000)⟩, ⟨areaIndex (3,4,7),false,(15933/62500)⟩,
   ⟨areaIndex (3,8,9),true,(189567/1000000)⟩, ⟨areaIndex (1,5,7),true,(253771/1000000)⟩, ⟨areaIndex (0,1,7),true,(32141/250000)⟩,
   ⟨areaIndex (0,8,9),false,(767107/1000000)⟩, ⟨areaIndex (3,4,7),true,(737/6250)⟩, ⟨areaIndex (2,7,9),true,(120653/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 31,[247, 14, 239],⟨areaIndex (3,5,7),true,(310169/1000000)⟩⟩, .regular ⟨.polynomial 32,[248, 7, 238],⟨areaIndex (3,5,9),true,(375567/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[245, 18, 241],⟨areaIndex (4,5,7),true,(151143/500000)⟩⟩, .regular ⟨.polynomial 7,[20, 2, 271, 266, 228],⟨areaIndex (2,3,7),true,(25921/250000)⟩⟩,
   .regular ⟨.polynomial 10,[265, 241, 5, 247, 220],⟨areaIndex (2,5,8),true,(30091/250000)⟩⟩, .regular ⟨.polynomial 42,[9, 28, 283, 18, 287, 1, 230],⟨areaIndex (0,2,7),true,(130063/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[212, 17, 243, 0, 280, 261, 15],⟨areaIndex (2,5,7),true,(125101/1000000)⟩⟩, .regular ⟨.polynomial 36,[10, 246, 273, 254, 275, 250, 12],⟨areaIndex (1,5,8),true,(178727/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[233, 0, 255],⟨areaIndex (1,3,8),false,(179611/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[239, 252, 215, 285, 17, 275, 16],⟨areaIndex (1,7,8),true,(29133/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[240, 253, 216, 286, 287, 20, 9],⟨areaIndex (3,7,8),true,(62087/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[2, 0, 1, 279, 281, 273, 11],⟨areaIndex (2,7,9),true,(7541/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(7541/62500)⟩, ⟨areaIndex (3,7,8),true,(62087/500000)⟩, ⟨areaIndex (1,7,8),true,(29133/250000)⟩,
   ⟨areaIndex (1,3,8),false,(179611/250000)⟩, ⟨areaIndex (1,5,8),true,(178727/1000000)⟩, ⟨areaIndex (2,5,7),true,(125101/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(130063/1000000)⟩, ⟨areaIndex (2,5,8),true,(30091/250000)⟩, ⟨areaIndex (2,3,7),true,(25921/250000)⟩,
   ⟨areaIndex (4,5,7),true,(151143/500000)⟩, ⟨areaIndex (3,5,9),true,(375567/1000000)⟩, ⟨areaIndex (3,5,7),true,(310169/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[231, 255, 7, 14, 274, 261, 10],⟨areaIndex (3,8,9),true,(18989/100000)⟩⟩, .regular ⟨.polynomial 29,[6, 1, 251],⟨areaIndex (2,5,9),true,(338757/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[261, 1, 251],⟨areaIndex (3,5,9),true,(37589/100000)⟩⟩, .regular ⟨.polynomial 10,[276, 252, 1, 258, 231],⟨areaIndex (2,5,8),true,(60183/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[235, 259, 0, 18, 278, 265, 1],⟨areaIndex (3,8,9),true,(19/100)⟩⟩, .regular ⟨.polynomial 32,[264, 0, 254],⟨areaIndex (3,5,9),true,(47/125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[237, 261, 2, 20, 280, 267, 0],⟨areaIndex (3,8,9),true,(95019/500000)⟩⟩, .regular ⟨.polynomial 32,[266, 0, 256],⟨areaIndex (3,5,9),true,(188019/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[239, 263, 4, 22, 282, 269, 0],⟨areaIndex (3,8,9),true,(190051/1000000)⟩⟩, .regular ⟨.polynomial 32,[268, 0, 258],⟨areaIndex (3,5,9),true,(376051/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(376051/1000000)⟩, ⟨areaIndex (3,8,9),true,(190051/1000000)⟩, ⟨areaIndex (3,5,9),true,(188019/500000)⟩,
   ⟨areaIndex (3,8,9),true,(95019/500000)⟩, ⟨areaIndex (3,5,9),true,(47/125)⟩, ⟨areaIndex (3,8,9),true,(19/100)⟩,
   ⟨areaIndex (2,5,8),true,(60183/500000)⟩, ⟨areaIndex (3,5,9),true,(37589/100000)⟩, ⟨areaIndex (2,5,9),true,(338757/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(18989/100000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(72233/250000)⟩, ⟨areaIndex (0,5,8),true,(160201/1000000)⟩, ⟨areaIndex (2,4,8),true,(151143/500000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(376051/1000000)⟩, ⟨areaIndex (4,5,7),true,(151143/500000)⟩]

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
  have hsub : exported.all (state19.contains) = true := by decide +kernel
  intro e he
  exact hb20 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmlpStage1
