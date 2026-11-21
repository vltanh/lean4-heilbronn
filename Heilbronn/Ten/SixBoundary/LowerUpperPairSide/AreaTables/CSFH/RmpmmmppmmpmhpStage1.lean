module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpmmmppmmpmHp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmhpStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(153/500)), ((21139/200000),(285287/1000000)), ((135501/250000),(881577/1000000)), ((606061/1000000),(907/1000)), ((458097/1000000),(699003/1000000)), ((813863/1000000),(1)), ((29579/250000),(14263/40000)), ((100423/250000),(95059/125000)), ((584999/1000000),(214213/250000)), ((212863/1000000),(595911/1000000)), ((5758/15625),(334577/500000)), ((240943/500000),(872419/1000000)), ((420967/500000),(1)), ((119863/1000000),(52619/100000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (0,4,6) true,
   Bracket.fact (1,3,6) true, Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false,
   Bracket.fact (0,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (1,4,6) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (6,7,8) true, Bracket.fact (0,6,7) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,5,6) false, Bracket.fact (1,6,7) false,
   Bracket.fact (3,5,6) true, Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true,
   Bracket.fact (1,7,9) false, Bracket.fact (5,6,9) true, Bracket.fact (2,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (0,6,8) false, Bracket.fact (1,6,8) false,
   Bracket.fact (4,6,8) true, Bracket.fact (6,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(335622541/500000000)⟩, ⟨areaIndex (3,7,9),false,(326662642137/1000000000000)⟩, ⟨areaIndex (2,6,9),false,(35702095177/62500000000)⟩,
   ⟨areaIndex (2,5,9),false,(18579827119/25000000000)⟩, ⟨areaIndex (2,4,9),false,(50214702433/100000000000)⟩, ⟨areaIndex (2,4,5),false,(366493388319/500000000000)⟩,
   ⟨areaIndex (2,3,4),false,(534099649/1000000000)⟩, ⟨areaIndex (1,6,9),false,(678581121037/1000000000000)⟩, ⟨areaIndex (1,5,9),false,(18998413041/20000000000)⟩,
   ⟨areaIndex (1,5,6),false,(8281452201/25000000000)⟩, ⟨areaIndex (1,4,9),false,(426032519537/500000000000)⟩, ⟨areaIndex (1,4,5),false,(699003/1000000)⟩,
   ⟨areaIndex (1,2,9),false,(20413067479/50000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,6,9),false,(640609/1000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(615218403411/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,6,9),true,(279/1000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,6,7),true,(279/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,6),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),true,(458097/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(196250974463/500000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(377289895413/500000000000)⟩, ⟨areaIndex (1,3,4),true,(84868147/250000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(61854164131/500000000000)⟩, ⟨areaIndex (1,2,6),true,(25780291291/250000000000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(279/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,2,4),true,(258164229/500000000)⟩,
   ⟨areaIndex (0,2,3),true,(47923032599/125000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(73967480463/500000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (335622541/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,7,9) true false
      [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12])] (326662642137/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,6,9) false false
      [((-1),[6, 13]), ((1),[2, 13]), ((1),[7, 12]), ((-1),[2, 7])] (35702095177/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (18579827119/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (50214702433/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (366493388319/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (534099649/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,6,9) false false
      [((-1),[6, 13]), ((1),[1, 13]), ((1),[7, 12]), ((-1),[1, 7])] (678581121037/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (18998413041/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,6) false false
      [((1),[1, 7]), ((1),[5, 6]), ((-1),[1, 5])] (8281452201/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (426032519537/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (699003/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (20413067479/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,6,9) false false
      [((-1),[6, 13]), ((1),[0, 6]), ((1),[7, 12]), ((-1),[0, 12])] (640609/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (615218403411/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (458097/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (196250974463/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (377289895413/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (84868147/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,8) true true
      [((-1),[2, 11]), ((1),[1, 11])] (61854164131/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,6) true true
      [((-1),[2, 7]), ((1),[1, 7])] (25780291291/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (258164229/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (47923032599/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (73967480463/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,2,5) 6

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,4,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (2,3,4) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (2,4,9) 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,3,6⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,1,2,4,6⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,1,2,6,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨7,1,4,6,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨7,2,4,6,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,0,4,6,7⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,0,5,6,7⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,1,2,5,8⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 4 1 2 5 6

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 5 0 2 4 6

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 4 0 6 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 4 0 7 8 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 4 3 5 8 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 6 0 5 8 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 4 8 0 5 7 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 5 6 1 2 4 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 5 9 0 1 3 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 5 9 0 1 4 6

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 5 9 1 2 4 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 5 9 1 4 7 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 5 9 2 3 4 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 6 7 0 3 5 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,3,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,4,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (0,4,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,5,7,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,6,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,7,8,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (1,2,4,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,2,5,6)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,4,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (1,5,6,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,7,8,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (2,3,4,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (2,4,6,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (2,4,7,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,5,7,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,6,7,9)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (3,5,8,9)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (4,5,7,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (4,5,8,9)

def clause49 : Clause := [(relation49.index facts false).getD []]

def terms50 : SignedPoly := [((1),[(0,6,9),(2,6,9)]), ((1023/1000),[(0,6,9)]), ((1023/1000),[(0,2,6)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 6) (b := 0) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms51 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms52 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms53 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,5,9)]), ((-1),[(5,6,7)]), ((-1),[(6,7,9)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 5 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms54 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((-1),[(5,6,7)]), ((-1),[(6,7,9)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 5 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms55 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation56 : Relation := .fan (0,5,7) 6

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (0,5,8) 6

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (0,6,9) 7

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (1,4,7) 8

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .fan (2,4,6) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (2,5,9) 7

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .fan (2,6,9) 7

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .fan (3,5,7) 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (3,5,9) 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (4,5,7) 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (4,6,7) 8

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (4,6,9) 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨4,1,5,7,8⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨5,1,4,6,7⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨7,2,3,4,6⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨9,0,3,5,6⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 0 6 1 2 5 9

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 1 7 0 4 6 9

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 2 4 0 5 7 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 2 4 3 5 7 8

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 6 9 2 3 4 7

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 7 8 1 2 4 5

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (0,5,6,7)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (2,3,6,7)

def clause79 : Clause := [(relation79.index facts true).getD []]

def terms80 : SignedPoly := [((-1),[(4,6,7),(1,4,7)]), ((-1023/1000),[(4,6,7)]), ((1023/1000),[(1,4,6)])]

def clause80 : Clause := [(terms80.index facts).getD []]

theorem clause80_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause80).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms80 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 6) (c := 0) (d := 1) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms80,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms81 : SignedPoly := [((1),[(2,6,9),(2,8,9)]), ((1023/1000),[(2,6,9)]), ((-1023/1000),[(2,6,8)])]

def clause81 : Clause := [(terms81.index facts).getD []]

theorem clause81_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause81).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms81 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 6) (c := 5) (d := 8) (e := 9) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms81,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation82 : Relation := .fan (1,2,3) 7

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .fan (2,3,6) 7

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨2,3,4,6,7⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .affine (1,2,3,7)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .affine (4,5,7,9)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (2,3,7,8)

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .affine (3,5,7,9)

def clause89 : Clause := [(relation89.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   clause50_holds S hs,
   clause51_holds S hs,
   clause52_holds S hs,
   clause53_holds S hs,
   clause54_holds S hs,
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   clause80_holds S hs,
   clause81_holds S hs,
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[16, 70, 24],⟨areaIndex (0,5,7),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[68, 61, 49],⟨areaIndex (1,2,4),true,(77427/250000)⟩⟩,
   .regular ⟨.polynomial 2,[70, 60, 48],⟨areaIndex (1,2,5),true,(289121/1000000)⟩⟩, .regular ⟨.polynomial 3,[13, 63, 31],⟨areaIndex (1,8,9),false,(333033/500000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 57, 53],⟨areaIndex (3,4,7),false,(3481/10000)⟩⟩, .regular ⟨.polynomial 5,[9, 54, 47],⟨areaIndex (4,7,9),false,(79037/250000)⟩⟩,
   .regular ⟨.polynomial 6,[87, 55, 86, 59, 12],⟨areaIndex (0,2,7),true,(78331/500000)⟩⟩, .regular ⟨.polynomial 7,[61, 56, 60, 58, 13],⟨areaIndex (2,5,7),true,(6269/31250)⟩⟩,
   .regular ⟨.polynomial 8,[70, 56, 68, 59, 22],⟨areaIndex (4,5,8),true,(20391/200000)⟩⟩, .regular ⟨.polynomial 9,[73, 55, 67, 63, 22],⟨areaIndex (3,5,6),true,(173631/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[72, 56, 68, 61, 23],⟨areaIndex (4,5,6),true,(20391/200000)⟩⟩, .regular ⟨.polynomial 11,[69, 56, 68, 57, 24],⟨areaIndex (5,6,9),true,(116627/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(116627/1000000)⟩, ⟨areaIndex (4,5,6),true,(20391/200000)⟩, ⟨areaIndex (3,5,6),true,(173631/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(20391/200000)⟩, ⟨areaIndex (2,5,7),true,(6269/31250)⟩, ⟨areaIndex (0,2,7),true,(78331/500000)⟩,
   ⟨areaIndex (4,7,9),false,(79037/250000)⟩, ⟨areaIndex (3,4,7),false,(3481/10000)⟩, ⟨areaIndex (1,8,9),false,(333033/500000)⟩,
   ⟨areaIndex (1,2,5),true,(289121/1000000)⟩, ⟨areaIndex (1,2,4),true,(77427/250000)⟩, ⟨areaIndex (0,5,7),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[73, 34, 68, 44, 6],⟨areaIndex (1,6,7),true,(10259/62500)⟩⟩, .regular ⟨.polynomial 13,[62, 35, 55, 45, 7],⟨areaIndex (2,6,7),true,(109429/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[89, 36, 84, 44, 8],⟨areaIndex (0,6,9),true,(286223/1000000)⟩⟩, .regular ⟨.polynomial 14,[90, 37, 85, 45, 30],⟨areaIndex (4,7,9),true,(70627/500000)⟩⟩,
   .regular ⟨.polynomial 15,[88, 38, 86, 4, 31],⟨areaIndex (5,7,9),true,(58841/500000)⟩⟩, .regular ⟨.polynomial 16,[83, 40, 74, 58, 13],⟨areaIndex (2,5,9),true,(151843/500000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 95, 64, 103, 76, 98, 36],⟨areaIndex (1,2,6),true,(144119/1000000)⟩⟩, .regular ⟨.polynomial 18,[99, 77, 69, 103, 96, 16, 30],⟨areaIndex (0,2,6),true,(72141/500000)⟩⟩,
   .regular ⟨.polynomial 19,[42, 100, 90, 70, 5, 69, 24],⟨areaIndex (0,6,7),true,(50077/250000)⟩⟩, .regular ⟨.polynomial 20,[42, 101, 90, 70, 91, 69, 25],⟨areaIndex (0,7,8),true,(82261/500000)⟩⟩,
   .regular ⟨.polynomial 21,[59, 69, 45, 77, 58, 70, 27],⟨areaIndex (3,8,9),true,(106197/1000000)⟩⟩, .regular ⟨.polynomial 22,[96, 67, 46, 3, 92, 69, 39],⟨areaIndex (2,6,8),true,(8323/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(8323/62500)⟩, ⟨areaIndex (3,8,9),true,(106197/1000000)⟩, ⟨areaIndex (0,7,8),true,(82261/500000)⟩,
   ⟨areaIndex (0,6,7),true,(50077/250000)⟩, ⟨areaIndex (0,2,6),true,(72141/500000)⟩, ⟨areaIndex (1,2,6),true,(144119/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(151843/500000)⟩, ⟨areaIndex (5,7,9),true,(58841/500000)⟩, ⟨areaIndex (4,7,9),true,(70627/500000)⟩,
   ⟨areaIndex (0,6,9),true,(286223/1000000)⟩, ⟨areaIndex (2,6,7),true,(109429/1000000)⟩, ⟨areaIndex (1,6,7),true,(10259/62500)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[7, 100, 94, 15, 96, 53, 23],⟨areaIndex (4,8,9),true,(15301/125000)⟩⟩, .regular ⟨.polynomial 24,[72, 83, 84, 71, 91, 14, 39],⟨areaIndex (5,6,9),true,(128847/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[112, 9, 89, 98, 108, 62, 34],⟨areaIndex (0,3,7),true,(4659/40000)⟩⟩, .regular ⟨.polynomial 26,[112, 1, 104, 84, 110, 60, 43],⟨areaIndex (1,4,6),true,(124469/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[26, 51, 76, 85, 88, 10, 28],⟨areaIndex (1,2,8),true,(181137/1000000)⟩⟩, .regular ⟨.polynomial 28,[90, 52, 58, 86, 89, 12, 29],⟨areaIndex (1,7,8),true,(18889/125000)⟩⟩,
   .regular ⟨.polynomial 29,[85, 13, 79, 66, 83, 63, 33],⟨areaIndex (3,4,7),true,(28501/250000)⟩⟩, .regular ⟨.polynomial 30,[110, 53, 67, 10, 109, 58, 47],⟨areaIndex (3,6,7),true,(166309/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 102, 66],⟨areaIndex (0,3,9),true,(12099/40000)⟩⟩, .regular ⟨.polynomial 32,[109, 11, 62],⟨areaIndex (0,4,7),true,(175261/500000)⟩⟩,
   .regular ⟨.polynomial 33,[51, 104, 18],⟨areaIndex (0,4,7),false,(645883/1000000)⟩⟩, .regular ⟨.polynomial 34,[51, 105, 18],⟨areaIndex (0,5,7),false,(133891/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(133891/200000)⟩, ⟨areaIndex (0,4,7),false,(645883/1000000)⟩, ⟨areaIndex (0,4,7),true,(175261/500000)⟩,
   ⟨areaIndex (0,3,9),true,(12099/40000)⟩, ⟨areaIndex (3,6,7),true,(166309/1000000)⟩, ⟨areaIndex (3,4,7),true,(28501/250000)⟩,
   ⟨areaIndex (1,7,8),true,(18889/125000)⟩, ⟨areaIndex (1,2,8),true,(181137/1000000)⟩, ⟨areaIndex (1,4,6),true,(124469/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(4659/40000)⟩, ⟨areaIndex (5,6,9),true,(128847/1000000)⟩, ⟨areaIndex (4,8,9),true,(15301/125000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[15, 106, 58],⟨areaIndex (0,6,9),true,(96577/250000)⟩⟩, .regular ⟨.polynomial 36,[15, 107, 58],⟨areaIndex (0,8,9),true,(175261/500000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 98, 86],⟨areaIndex (1,2,4),true,(367137/1000000)⟩⟩, .regular ⟨.polynomial 38,[20, 97, 85],⟨areaIndex (1,2,5),true,(330119/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[100, 10, 69],⟨areaIndex (1,4,7),true,(42139/125000)⟩⟩, .regular ⟨.polynomial 40,[99, 28, 68],⟨areaIndex (1,5,7),true,(5471/15625)⟩⟩,
   .regular ⟨.polynomial 41,[12, 98, 63],⟨areaIndex (1,8,9),true,(42139/125000)⟩⟩, .regular ⟨.polynomial 42,[96, 92, 12],⟨areaIndex (2,3,4),true,(75001/250000)⟩⟩,
   .regular ⟨.polynomial 43,[92, 20, 75],⟨areaIndex (2,4,6),true,(4987/15625)⟩⟩, .regular ⟨.polynomial 44,[94, 87, 29],⟨areaIndex (2,4,9),true,(163627/500000)⟩⟩,
   .regular ⟨.polynomial 45,[38, 88, 29],⟨areaIndex (2,5,9),true,(41129/100000)⟩⟩, .regular ⟨.polynomial 46,[33, 89, 69],⟨areaIndex (2,6,9),true,(295429/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(295429/1000000)⟩, ⟨areaIndex (2,5,9),true,(41129/100000)⟩, ⟨areaIndex (2,4,9),true,(163627/500000)⟩,
   ⟨areaIndex (2,4,6),true,(4987/15625)⟩, ⟨areaIndex (2,3,4),true,(75001/250000)⟩, ⟨areaIndex (1,8,9),true,(42139/125000)⟩,
   ⟨areaIndex (1,5,7),true,(5471/15625)⟩, ⟨areaIndex (1,4,7),true,(42139/125000)⟩, ⟨areaIndex (1,2,5),true,(330119/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(367137/1000000)⟩, ⟨areaIndex (0,8,9),true,(175261/500000)⟩, ⟨areaIndex (0,6,9),true,(96577/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[85, 25, 71],⟨areaIndex (3,5,9),true,(292197/1000000)⟩⟩, .regular ⟨.polynomial 48,[40, 78, 74],⟨areaIndex (4,5,7),true,(57591/200000)⟩⟩,
   .regular ⟨.polynomial 49,[41, 25, 73],⟨areaIndex (4,5,9),true,(317363/1000000)⟩⟩, .support 50 ⟨areaIndex (0,6,9), areaIndex (2,6,9), areaIndex (0,2,6), (1023/1000)⟩ [14, 53] ⟨areaIndex (0,2,6),true,(170597/1000000)⟩,
   .regular ⟨.polynomial 51,[92],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 51,[107],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 52,[10],⟨areaIndex (2,4,5),false,(174999/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[75, 101, 129, 3, 130, 9, 4],⟨areaIndex (4,6,9),true,(90923/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,5,9, true⟩,[76, 102, 130, 4, 128, 9],⟨areaIndex (5,6,9),true,(132479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[77, 103, 131, 5, 19, 98, 80],⟨areaIndex (6,8,9),true,(1827/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[76, 47, 132, 135, 140, 17, 16],⟨areaIndex (1,6,7),true,(42193/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[24, 88, 37, 135, 77, 23],⟨areaIndex (0,5,8),false,(279623/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(279623/500000)⟩, ⟨areaIndex (1,6,7),true,(42193/250000)⟩, ⟨areaIndex (6,8,9),true,(1827/12500)⟩,
   ⟨areaIndex (5,6,9),true,(132479/1000000)⟩, ⟨areaIndex (4,6,9),true,(90923/250000)⟩, ⟨areaIndex (2,4,5),false,(174999/250000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,6),true,(170597/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(317363/1000000)⟩, ⟨areaIndex (4,5,7),true,(57591/200000)⟩, ⟨areaIndex (3,5,9),true,(292197/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[77, 44, 130, 26, 147, 21, 126],⟨areaIndex (1,2,7),true,(60983/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[78, 36, 23, 137, 148, 22, 127],⟨areaIndex (1,2,8),true,(202177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,2,7, false⟩,[2, 88, 133, 136, 55, 54, 105],⟨areaIndex (2,6,7),true,(121481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[79, 6, 26, 137, 150, 23, 129],⟨areaIndex (1,2,6),true,(7883/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[79, 86, 134, 43, 149, 36, 74],⟨areaIndex (1,4,7),false,(565123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,5, false⟩,[80, 87, 135, 44, 149, 74, 73],⟨areaIndex (1,5,7),false,(354351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[81, 88, 136, 45, 141, 10],⟨areaIndex (4,7,9),true,(153549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[82, 89, 137, 46, 140, 93, 90],⟨areaIndex (5,7,8),true,(60001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,5,9, true⟩,[83, 90, 138, 47, 140, 11],⟨areaIndex (5,7,9),true,(119983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[83, 117, 129, 7, 81, 73],⟨areaIndex (2,8,9),false,(86141/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,3,4, false⟩,[83, 116, 128, 6, 135, 26, 110],⟨areaIndex (3,4,6),true,(29471/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,5, false⟩,[6, 100, 41, 131, 133, 21],⟨areaIndex (4,5,8),true,(5599/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(5599/50000)⟩, ⟨areaIndex (3,4,6),true,(29471/200000)⟩, ⟨areaIndex (2,8,9),false,(86141/200000)⟩,
   ⟨areaIndex (5,7,9),true,(119983/1000000)⟩, ⟨areaIndex (5,7,8),true,(60001/500000)⟩, ⟨areaIndex (4,7,9),true,(153549/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(354351/500000)⟩, ⟨areaIndex (1,4,7),false,(565123/1000000)⟩, ⟨areaIndex (1,2,6),true,(7883/40000)⟩,
   ⟨areaIndex (2,6,7),true,(121481/1000000)⟩, ⟨areaIndex (1,2,8),true,(202177/1000000)⟩, ⟨areaIndex (1,2,7),true,(60983/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[7, 101, 42, 132, 131, 5],⟨areaIndex (4,8,9),true,(139477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[83, 6, 129, 32, 156, 150, 36],⟨areaIndex (0,6,7),true,(52261/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[84, 1, 31, 134, 159, 149],⟨areaIndex (0,4,8),true,(99963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[85, 2, 32, 135, 158, 152, 38],⟨areaIndex (0,6,8),true,(125013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,6), 7,3,4, false⟩,[83, 98, 132, 17, 141, 5, 114],⟨areaIndex (3,4,7),true,(33557/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[83, 0, 126, 130, 164, 163, 162],⟨areaIndex (0,1,7),true,(116191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[84, 1, 127, 131, 38, 142, 140],⟨areaIndex (1,5,7),true,(41489/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[85, 2, 128, 132, 26, 119],⟨areaIndex (3,5,7),false,(17967/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[86, 3, 129, 133, 25, 26],⟨areaIndex (4,5,7),false,(101901/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[87, 4, 130, 134, 85, 119],⟨areaIndex (4,7,9),false,(311081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[88, 5, 131, 135, 128, 72, 71],⟨areaIndex (5,6,7),true,(108599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[13, 104, 125, 126, 39, 122, 121],⟨areaIndex (3,4,7),true,(137697/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(137697/1000000)⟩, ⟨areaIndex (5,6,7),true,(108599/1000000)⟩, ⟨areaIndex (4,7,9),false,(311081/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(101901/200000)⟩, ⟨areaIndex (3,5,7),false,(17967/31250)⟩, ⟨areaIndex (1,5,7),true,(41489/100000)⟩,
   ⟨areaIndex (0,1,7),true,(116191/1000000)⟩, ⟨areaIndex (3,4,7),true,(33557/250000)⟩, ⟨areaIndex (0,6,8),true,(125013/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(99963/1000000)⟩, ⟨areaIndex (0,6,7),true,(52261/250000)⟩, ⟨areaIndex (4,8,9),true,(139477/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 16, 113, 12, 45, 44, 23],⟨areaIndex (1,2,8),true,(27213/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[4, 17, 114, 13, 44, 6],⟨areaIndex (1,7,8),true,(19391/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[5, 18, 115, 14, 124, 37, 120],⟨areaIndex (3,8,9),true,(129359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,6, true⟩,[87, 110, 14, 15, 42, 133, 39],⟨areaIndex (2,6,8),true,(31621/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[88, 111, 15, 16, 120, 5, 110],⟨areaIndex (6,7,8),true,(122011/1000000)⟩⟩, .regular ⟨.polynomial 53,[6, 111],⟨areaIndex (0,5,9),true,(708449/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 112],⟨areaIndex (1,5,9),true,(708449/1000000)⟩⟩, .regular ⟨.polynomial 55,[134, 23],⟨areaIndex (2,3,5),true,(179963/250000)⟩⟩,
   .regular ⟨.polynomial 56,[166, 18, 9],⟨areaIndex (0,5,7),true,(410643/1000000)⟩⟩, .regular ⟨.polynomial 57,[167, 17, 119],⟨areaIndex (0,5,8),true,(311013/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[20, 164, 116],⟨areaIndex (0,6,9),true,(98761/250000)⟩⟩, .regular ⟨.polynomial 1,[10, 155, 143],⟨areaIndex (1,2,4),true,(50463/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(50463/125000)⟩, ⟨areaIndex (0,6,9),true,(98761/250000)⟩, ⟨areaIndex (0,5,8),true,(311013/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(410643/1000000)⟩, ⟨areaIndex (2,3,5),true,(179963/250000)⟩, ⟨areaIndex (1,5,9),true,(708449/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(708449/1000000)⟩, ⟨areaIndex (6,7,8),true,(122011/1000000)⟩, ⟨areaIndex (2,6,8),true,(31621/200000)⟩,
   ⟨areaIndex (3,8,9),true,(129359/1000000)⟩, ⟨areaIndex (1,7,8),true,(19391/125000)⟩, ⟨areaIndex (1,2,8),true,(27213/125000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 2,[32, 154, 142],⟨areaIndex (1,2,5),true,(15323/40000)⟩⟩, .regular ⟨.polynomial 59,[157, 11, 126],⟨areaIndex (1,4,7),true,(42641/125000)⟩⟩,
   .regular ⟨.polynomial 4,[151, 147, 14],⟨areaIndex (2,3,4),true,(323697/1000000)⟩⟩, .regular ⟨.polynomial 60,[147, 11, 130],⟨areaIndex (2,4,6),true,(68821/200000)⟩⟩,
   .regular ⟨.polynomial 5,[149, 142, 33],⟨areaIndex (2,4,9),true,(339549/1000000)⟩⟩, .regular ⟨.polynomial 61,[93, 143, 32],⟨areaIndex (2,5,9),true,(413591/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[39, 144, 124],⟨areaIndex (2,6,9),true,(307481/1000000)⟩⟩, .regular ⟨.polynomial 63,[140, 138, 35],⟨areaIndex (3,5,7),true,(153001/500000)⟩⟩,
   .regular ⟨.polynomial 64,[141, 17, 127],⟨areaIndex (3,5,9),true,(315359/1000000)⟩⟩, .regular ⟨.polynomial 65,[33, 134, 37],⟨areaIndex (4,5,7),true,(162491/500000)⟩⟩,
   .regular ⟨.polynomial 66,[137, 135, 17],⟨areaIndex (4,6,7),true,(308011/1000000)⟩⟩, .regular ⟨.polynomial 67,[138, 34, 49],⟨areaIndex (4,6,9),true,(378637/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,6,9),true,(378637/1000000)⟩, ⟨areaIndex (4,6,7),true,(308011/1000000)⟩, ⟨areaIndex (4,5,7),true,(162491/500000)⟩,
   ⟨areaIndex (3,5,9),true,(315359/1000000)⟩, ⟨areaIndex (3,5,7),true,(153001/500000)⟩, ⟨areaIndex (2,6,9),true,(307481/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(413591/1000000)⟩, ⟨areaIndex (2,4,9),true,(339549/1000000)⟩, ⟨areaIndex (2,4,6),true,(68821/200000)⟩,
   ⟨areaIndex (2,3,4),true,(323697/1000000)⟩, ⟨areaIndex (1,4,7),true,(42641/125000)⟩, ⟨areaIndex (1,2,5),true,(15323/40000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 7,[16, 157, 161, 159, 114],⟨areaIndex (2,5,7),true,(20511/100000)⟩⟩, .regular ⟨.polynomial 68,[171, 138, 169, 3, 44],⟨areaIndex (4,5,8),true,(118073/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[174, 156, 168, 18, 123],⟨areaIndex (3,5,6),true,(17673/100000)⟩⟩, .regular ⟨.polynomial 11,[169, 9, 20, 157, 124],⟨areaIndex (5,6,9),true,(134491/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[174, 29, 170, 6, 46],⟨areaIndex (4,5,6),true,(102791/1000000)⟩⟩, .regular ⟨.polynomial 70,[166, 6, 162, 81, 108],⟨areaIndex (2,6,7),true,(126721/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[81, 2, 19, 9, 130],⟨areaIndex (3,6,9),true,(187767/1000000)⟩⟩, .regular ⟨.polynomial 14,[190, 137, 185, 7, 130],⟨areaIndex (4,7,9),true,(155719/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[26, 138, 186, 4, 131],⟨areaIndex (5,7,9),true,(122373/1000000)⟩⟩, .regular ⟨.polynomial 72,[20, 22, 15, 200, 183, 191, 125],⟨areaIndex (0,2,6),true,(104453/500000)⟩⟩,
   .regular ⟨.polynomial 73,[195, 174, 10, 40, 23, 20, 135],⟨areaIndex (1,6,7),true,(8517/40000)⟩⟩, .regular ⟨.polynomial 74,[26, 167, 51, 199, 25, 168, 64],⟨areaIndex (0,7,8),true,(184393/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(184393/1000000)⟩, ⟨areaIndex (1,6,7),true,(8517/40000)⟩, ⟨areaIndex (0,2,6),true,(104453/500000)⟩,
   ⟨areaIndex (5,7,9),true,(122373/1000000)⟩, ⟨areaIndex (4,7,9),true,(155719/1000000)⟩, ⟨areaIndex (3,6,9),true,(187767/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(126721/1000000)⟩, ⟨areaIndex (4,5,6),true,(102791/1000000)⟩, ⟨areaIndex (5,6,9),true,(134491/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(17673/100000)⟩, ⟨areaIndex (4,5,8),true,(118073/1000000)⟩, ⟨areaIndex (2,5,7),true,(20511/100000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 19,[142, 200, 190, 20, 25, 169, 124],⟨areaIndex (0,6,7),true,(5813/25000)⟩⟩, .regular ⟨.polynomial 75,[17, 169, 53, 22, 158, 170, 66],⟨areaIndex (3,7,8),true,(54251/500000)⟩⟩,
   .regular ⟨.polynomial 21,[159, 21, 145, 23, 17, 170, 67],⟨areaIndex (3,8,9),true,(26003/200000)⟩⟩, .regular ⟨.polynomial 22,[29, 20, 146, 5, 85, 169, 139],⟨areaIndex (2,6,8),true,(83883/500000)⟩⟩,
   .regular ⟨.polynomial 24,[23, 182, 183, 170, 190, 11, 138],⟨areaIndex (5,6,9),true,(27241/200000)⟩⟩, .regular ⟨.polynomial 25,[211, 8, 188, 35, 47, 20, 133],⟨areaIndex (0,3,7),true,(64997/500000)⟩⟩,
   .regular ⟨.polynomial 30,[205, 148, 21, 5, 93, 43, 142],⟨areaIndex (3,6,7),true,(193967/1000000)⟩⟩, .regular ⟨.polynomial 76,[28, 149, 176, 12, 180, 19, 129],⟨areaIndex (3,4,7),true,(144913/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[32, 60, 190, 171, 31, 157, 73],⟨areaIndex (1,7,8),true,(172249/1000000)⟩⟩, .regular ⟨.polynomial 31,[3, 199, 163],⟨areaIndex (0,3,9),true,(157997/500000)⟩⟩,
   .regular ⟨.polynomial 32,[55, 10, 159],⟨areaIndex (0,4,7),true,(94339/250000)⟩⟩, .regular ⟨.polynomial 78,[205, 10, 48],⟨areaIndex (0,5,7),true,(434119/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(434119/1000000)⟩, ⟨areaIndex (0,4,7),true,(94339/250000)⟩, ⟨areaIndex (0,3,9),true,(157997/500000)⟩,
   ⟨areaIndex (1,7,8),true,(172249/1000000)⟩, ⟨areaIndex (3,4,7),true,(144913/1000000)⟩, ⟨areaIndex (3,6,7),true,(193967/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(64997/500000)⟩, ⟨areaIndex (5,6,9),true,(27241/200000)⟩, ⟨areaIndex (2,6,8),true,(83883/500000)⟩,
   ⟨areaIndex (3,8,9),true,(26003/200000)⟩, ⟨areaIndex (3,7,8),true,(54251/500000)⟩, ⟨areaIndex (0,6,7),true,(5813/25000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 34,[148, 202, 15],⟨areaIndex (0,5,7),false,(166191/250000)⟩⟩, .regular ⟨.polynomial 35,[12, 203, 155],⟨areaIndex (0,6,9),true,(10463/25000)⟩⟩,
   .regular ⟨.polynomial 39,[194, 5, 163],⟨areaIndex (1,4,7),true,(358249/1000000)⟩⟩, .regular ⟨.polynomial 41,[6, 191, 156],⟨areaIndex (1,8,9),true,(358249/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[189, 185, 8],⟨areaIndex (2,3,4),true,(330913/1000000)⟩⟩, .regular ⟨.polynomial 79,[190, 23, 10],⟨areaIndex (2,3,6),true,(51711/125000)⟩⟩,
   .regular ⟨.polynomial 43,[186, 14, 169],⟨areaIndex (2,4,6),true,(176883/500000)⟩⟩, .regular ⟨.polynomial 44,[188, 181, 23],⟨areaIndex (2,4,9),true,(341719/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[26, 182, 162],⟨areaIndex (2,6,9),true,(312721/1000000)⟩⟩, .regular ⟨.polynomial 47,[178, 18, 164],⟨areaIndex (3,5,9),true,(63203/200000)⟩⟩,
   .regular ⟨.polynomial 48,[32, 171, 74],⟨areaIndex (4,5,7),true,(13243/40000)⟩⟩, .regular ⟨.polynomial 49,[33, 70, 166],⟨areaIndex (4,5,9),true,(7011/20000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(7011/20000)⟩, ⟨areaIndex (4,5,7),true,(13243/40000)⟩, ⟨areaIndex (3,5,9),true,(63203/200000)⟩,
   ⟨areaIndex (2,6,9),true,(312721/1000000)⟩, ⟨areaIndex (2,4,9),true,(341719/1000000)⟩, ⟨areaIndex (2,4,6),true,(176883/500000)⟩,
   ⟨areaIndex (2,3,6),true,(51711/125000)⟩, ⟨areaIndex (2,3,4),true,(330913/1000000)⟩, ⟨areaIndex (1,8,9),true,(358249/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(358249/1000000)⟩, ⟨areaIndex (0,6,9),true,(10463/25000)⟩, ⟨areaIndex (0,5,7),false,(166191/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.support 80 ⟨areaIndex (4,6,7), areaIndex (1,4,7), areaIndex (1,4,6), (1023/1000)⟩ [37, 79] ⟨areaIndex (1,4,6),true,(6893/50000)⟩, .support 81 ⟨areaIndex (2,6,9), areaIndex (2,8,9), areaIndex (2,6,8), (1023/1000)⟩ [4, 75] ⟨areaIndex (2,6,8),true,(90529/500000)⟩,
   .regular ⟨.polynomial 51,[54],⟨areaIndex (3,4,5),false,(70037/250000)⟩⟩, .regular ⟨.polynomial 52,[10],⟨areaIndex (2,4,5),false,(669087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[168, 194, 222, 30, 223, 8, 4],⟨areaIndex (4,6,9),true,(4829/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[166, 33, 219, 18, 236, 53, 215],⟨areaIndex (1,2,7),true,(12583/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,3,9, true⟩,[17, 67, 29, 224, 20, 8, 184],⟨areaIndex (3,6,9),true,(41487/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[167, 26, 17, 225, 238, 54, 217],⟨areaIndex (1,2,6),true,(46187/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[168, 35, 222, 20, 236, 160],⟨areaIndex (1,5,7),false,(704541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[168, 175, 223, 32, 238, 8, 163],⟨areaIndex (1,4,7),false,(563179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[169, 176, 224, 33, 229, 5],⟨areaIndex (4,7,9),true,(78417/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[170, 177, 225, 34, 61, 181, 178],⟨areaIndex (5,7,8),true,(124649/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(124649/1000000)⟩, ⟨areaIndex (4,7,9),true,(78417/500000)⟩, ⟨areaIndex (1,4,7),false,(563179/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(704541/1000000)⟩, ⟨areaIndex (1,2,6),true,(46187/200000)⟩, ⟨areaIndex (3,6,9),true,(41487/200000)⟩,
   ⟨areaIndex (1,2,7),true,(12583/100000)⟩, ⟨areaIndex (4,6,9),true,(4829/12500)⟩, ⟨areaIndex (2,4,5),false,(669087/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(70037/250000)⟩, ⟨areaIndex (2,6,8),true,(90529/500000)⟩, ⟨areaIndex (1,4,6),true,(6893/50000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,6), 7,5,9, true⟩,[171, 178, 226, 35, 66, 31],⟨areaIndex (5,7,9),true,(61311/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[170, 203, 215, 5, 216, 17, 13],⟨areaIndex (4,6,9),true,(386573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,5, false⟩,[4, 187, 29, 218, 220, 15],⟨areaIndex (4,5,8),true,(119487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[5, 188, 30, 219, 218, 4],⟨areaIndex (4,8,9),true,(140501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[170, 0, 24, 220, 243, 237, 26],⟨areaIndex (0,6,8),true,(128529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[8, 78, 42, 219, 223, 18],⟨areaIndex (4,5,6),true,(104203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[168, 34, 211, 215, 65, 226, 224],⟨areaIndex (1,5,7),true,(112351/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[169, 35, 212, 216, 25, 24],⟨areaIndex (2,6,7),true,(2088/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[170, 36, 213, 217, 16, 17],⟨areaIndex (4,5,7),false,(484859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[171, 37, 214, 218, 211, 54, 3],⟨areaIndex (5,6,7),true,(10953/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[1, 10, 195, 7, 184, 33],⟨areaIndex (0,5,8),false,(13113/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 11, 196, 8, 71, 70, 17],⟨areaIndex (1,2,8),true,(15413/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(15413/62500)⟩, ⟨areaIndex (0,5,8),false,(13113/25000)⟩, ⟨areaIndex (5,6,7),true,(10953/100000)⟩,
   ⟨areaIndex (4,5,7),false,(484859/1000000)⟩, ⟨areaIndex (2,6,7),true,(2088/15625)⟩, ⟨areaIndex (1,5,7),true,(112351/250000)⟩,
   ⟨areaIndex (4,5,6),true,(104203/1000000)⟩, ⟨areaIndex (0,6,8),true,(128529/1000000)⟩, ⟨areaIndex (4,8,9),true,(140501/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(119487/1000000)⟩, ⟨areaIndex (4,6,9),true,(386573/1000000)⟩, ⟨areaIndex (5,7,9),true,(61311/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[3, 12, 197, 9, 33, 5],⟨areaIndex (1,7,8),true,(178299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 13, 198, 10, 207, 27, 203],⟨areaIndex (3,8,9),true,(4243/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[170, 193, 10, 11, 63, 4, 192],⟨areaIndex (6,7,8),true,(126249/1000000)⟩⟩, .regular ⟨.polynomial 53,[5, 193],⟨areaIndex (0,5,9),true,(35469/50000)⟩⟩,
   .regular ⟨.polynomial 55,[215, 16],⟨areaIndex (2,3,5),true,(724499/1000000)⟩⟩, .regular ⟨.polynomial 57,[247, 12, 199],⟨areaIndex (0,5,8),true,(314529/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[24, 237, 227],⟨areaIndex (1,2,3),true,(31183/100000)⟩⟩, .regular ⟨.polynomial 1,[7, 235, 223],⟨areaIndex (1,2,4),true,(13519/31250)⟩⟩,
   .regular ⟨.polynomial 2,[24, 234, 222],⟨areaIndex (1,2,5),true,(83387/200000)⟩⟩, .regular ⟨.polynomial 59,[237, 8, 206],⟨areaIndex (1,4,7),true,(364299/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[231, 14, 51],⟨areaIndex (2,3,6),true,(420599/1000000)⟩⟩, .regular ⟨.polynomial 60,[227, 33, 210],⟨areaIndex (2,4,6),true,(183529/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(183529/500000)⟩, ⟨areaIndex (2,3,6),true,(420599/1000000)⟩, ⟨areaIndex (1,4,7),true,(364299/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(83387/200000)⟩, ⟨areaIndex (1,2,4),true,(13519/31250)⟩, ⟨areaIndex (1,2,3),true,(31183/100000)⟩,
   ⟨areaIndex (0,5,8),true,(314529/1000000)⟩, ⟨areaIndex (2,3,5),true,(724499/1000000)⟩, ⟨areaIndex (0,5,9),true,(35469/50000)⟩,
   ⟨areaIndex (6,7,8),true,(126249/1000000)⟩, ⟨areaIndex (3,8,9),true,(4243/31250)⟩, ⟨areaIndex (1,7,8),true,(178299/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 5,[229, 222, 25],⟨areaIndex (2,4,9),true,(171417/500000)⟩⟩, .regular ⟨.polynomial 61,[72, 223, 24],⟨areaIndex (2,5,9),true,(105183/250000)⟩⟩,
   .regular ⟨.polynomial 63,[219, 60, 26],⟨areaIndex (3,5,7),true,(326151/1000000)⟩⟩, .regular ⟨.polynomial 64,[220, 13, 206],⟨areaIndex (3,5,9),true,(20111/62500)⟩⟩,
   .regular ⟨.polynomial 65,[25, 213, 28],⟨areaIndex (4,5,7),true,(21071/62500)⟩⟩, .regular ⟨.polynomial 66,[216, 214, 14],⟨areaIndex (4,6,7),true,(312249/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[11, 235, 10, 239, 192],⟨areaIndex (1,2,7),true,(1037/8000)⟩⟩, .regular ⟨.polynomial 7,[14, 236, 240, 238, 193],⟨areaIndex (2,5,7),true,(205919/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[9, 237, 241, 8, 194],⟨areaIndex (2,6,7),true,(2743/20000)⟩⟩, .regular ⟨.polynomial 68,[251, 218, 249, 4, 35],⟨areaIndex (4,5,8),true,(15061/125000)⟩⟩,
   .regular ⟨.polynomial 9,[254, 236, 248, 17, 203],⟨areaIndex (3,5,6),true,(177287/1000000)⟩⟩, .regular ⟨.polynomial 69,[253, 25, 249, 6, 38],⟨areaIndex (4,5,6),true,(105521/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(105521/1000000)⟩, ⟨areaIndex (3,5,6),true,(177287/1000000)⟩, ⟨areaIndex (4,5,8),true,(15061/125000)⟩,
   ⟨areaIndex (2,6,7),true,(2743/20000)⟩, ⟨areaIndex (2,5,7),true,(205919/1000000)⟩, ⟨areaIndex (1,2,7),true,(1037/8000)⟩,
   ⟨areaIndex (4,6,7),true,(312249/1000000)⟩, ⟨areaIndex (4,5,7),true,(21071/62500)⟩, ⟨areaIndex (3,5,9),true,(20111/62500)⟩,
   ⟨areaIndex (3,5,7),true,(326151/1000000)⟩, ⟨areaIndex (2,5,9),true,(105183/250000)⟩, ⟨areaIndex (2,4,9),true,(171417/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 14,[267, 214, 262, 34, 207],⟨areaIndex (4,7,9),true,(156871/1000000)⟩⟩, .regular ⟨.polynomial 15,[21, 215, 263, 68, 208],⟨areaIndex (5,7,9),true,(122757/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[17, 60, 12, 277, 260, 268, 202],⟨areaIndex (0,2,6),true,(23399/100000)⟩⟩, .regular ⟨.polynomial 73,[272, 251, 37, 117, 61, 17, 212],⟨areaIndex (1,6,7),true,(23409/100000)⟩⟩,
   .regular ⟨.polynomial 19,[218, 276, 266, 16, 62, 245, 200],⟨areaIndex (0,6,7),true,(241119/1000000)⟩⟩, .regular ⟨.polynomial 75,[14, 245, 41, 60, 234, 246, 49],⟨areaIndex (3,7,8),true,(29977/250000)⟩⟩,
   .regular ⟨.polynomial 21,[235, 17, 221, 61, 14, 246, 50],⟨areaIndex (3,8,9),true,(138373/1000000)⟩⟩, .regular ⟨.polynomial 24,[18, 257, 258, 245, 265, 7, 213],⟨areaIndex (5,6,9),true,(68463/500000)⟩⟩,
   .regular ⟨.polynomial 25,[286, 6, 263, 28, 122, 16, 208],⟨areaIndex (0,3,7),true,(130939/1000000)⟩⟩, .regular ⟨.polynomial 30,[280, 223, 17, 4, 71, 35, 217],⟨areaIndex (3,6,7),true,(25101/125000)⟩⟩,
   .regular ⟨.polynomial 76,[65, 224, 251, 51, 255, 44, 204],⟨areaIndex (3,4,7),true,(75291/500000)⟩⟩, .regular ⟨.polynomial 77,[27, 47, 265, 246, 26, 232, 55],⟨areaIndex (1,7,8),true,(193101/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(193101/1000000)⟩, ⟨areaIndex (3,4,7),true,(75291/500000)⟩, ⟨areaIndex (3,6,7),true,(25101/125000)⟩,
   ⟨areaIndex (0,3,7),true,(130939/1000000)⟩, ⟨areaIndex (5,6,9),true,(68463/500000)⟩, ⟨areaIndex (3,8,9),true,(138373/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(29977/250000)⟩, ⟨areaIndex (0,6,7),true,(241119/1000000)⟩, ⟨areaIndex (1,6,7),true,(23409/100000)⟩,
   ⟨areaIndex (0,2,6),true,(23399/100000)⟩, ⟨areaIndex (5,7,9),true,(122757/1000000)⟩, ⟨areaIndex (4,7,9),true,(156871/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 31,[3, 274, 238],⟨areaIndex (0,3,9),true,(316939/1000000)⟩⟩, .regular ⟨.polynomial 78,[279, 8, 39],⟨areaIndex (0,5,7),true,(443649/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[222, 276, 12],⟨areaIndex (0,5,7),false,(33219/50000)⟩⟩, .regular ⟨.polynomial 35,[10, 277, 229],⟨areaIndex (0,6,9),true,(427119/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[21, 271, 261],⟨areaIndex (1,2,3),true,(101/320)⟩⟩, .regular ⟨.polynomial 39,[269, 5, 238],⟨areaIndex (1,4,7),true,(379101/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 266, 231],⟨areaIndex (1,8,9),true,(379101/1000000)⟩⟩, .regular ⟨.polynomial 42,[264, 260, 8],⟨areaIndex (2,3,4),true,(168291/500000)⟩⟩,
   .regular ⟨.polynomial 79,[265, 23, 10],⟨areaIndex (2,3,6),true,(215479/500000)⟩⟩, .regular ⟨.polynomial 44,[262, 255, 20],⟨areaIndex (2,4,9),true,(342871/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[25, 256, 236],⟨areaIndex (2,6,9),true,(6463/20000)⟩⟩, .regular ⟨.polynomial 47,[252, 16, 238],⟨areaIndex (3,5,9),true,(324373/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(324373/1000000)⟩, ⟨areaIndex (2,6,9),true,(6463/20000)⟩, ⟨areaIndex (2,4,9),true,(342871/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(215479/500000)⟩, ⟨areaIndex (2,3,4),true,(168291/500000)⟩, ⟨areaIndex (1,8,9),true,(379101/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(379101/1000000)⟩, ⟨areaIndex (1,2,3),true,(101/320)⟩, ⟨areaIndex (0,6,9),true,(427119/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(33219/50000)⟩, ⟨areaIndex (0,5,7),true,(443649/1000000)⟩, ⟨areaIndex (0,3,9),true,(316939/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 48,[26, 245, 60],⟨areaIndex (4,5,7),true,(338137/1000000)⟩⟩, .regular ⟨.polynomial 49,[27, 57, 240],⟨areaIndex (4,5,9),true,(353989/1000000)⟩⟩,
   .support 80 ⟨areaIndex (4,6,7), areaIndex (1,4,7), areaIndex (1,4,6), (1023/1000)⟩ [32, 64] ⟨areaIndex (1,4,6),true,(2807/20000)⟩, .support 81 ⟨areaIndex (2,6,9), areaIndex (2,8,9), areaIndex (2,6,8), (1023/1000)⟩ [4, 149] ⟨areaIndex (2,6,8),true,(23387/125000)⟩,
   .regular ⟨.polynomial 51,[47],⟨areaIndex (3,4,5),false,(275501/1000000)⟩⟩, .regular ⟨.polynomial 52,[9],⟨areaIndex (2,4,5),false,(331709/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[242, 268, 296, 27, 297, 8, 4],⟨areaIndex (4,6,9),true,(388309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,3,9, true⟩,[56, 249, 62, 297, 18, 7, 24],⟨areaIndex (3,6,9),true,(215611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[240, 24, 16, 298, 311, 47, 290],⟨areaIndex (1,2,6),true,(250201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[241, 31, 295, 19, 309, 233],⟨areaIndex (1,5,7),false,(352043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[241, 248, 296, 29, 311, 7, 236],⟨areaIndex (1,4,7),false,(281409/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[242, 249, 297, 30, 302, 4],⟨areaIndex (4,7,9),true,(157123/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(157123/1000000)⟩, ⟨areaIndex (1,4,7),false,(281409/500000)⟩, ⟨areaIndex (1,5,7),false,(352043/500000)⟩,
   ⟨areaIndex (1,2,6),true,(250201/1000000)⟩, ⟨areaIndex (3,6,9),true,(215611/1000000)⟩, ⟨areaIndex (4,6,9),true,(388309/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(331709/500000)⟩, ⟨areaIndex (3,4,5),false,(275501/1000000)⟩, ⟨areaIndex (2,6,8),true,(23387/125000)⟩,
   ⟨areaIndex (1,4,6),true,(2807/20000)⟩, ⟨areaIndex (4,5,9),true,(353989/1000000)⟩, ⟨areaIndex (4,5,7),true,(338137/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[243, 250, 298, 31, 54, 254, 251],⟨areaIndex (5,7,8),true,(3129/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,9, true⟩,[244, 251, 299, 32, 57, 29],⟨areaIndex (5,7,9),true,(122861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[243, 276, 288, 5, 289, 16, 12],⟨areaIndex (4,6,9),true,(388543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,5, false⟩,[4, 260, 27, 291, 293, 14],⟨areaIndex (4,5,8),true,(12073/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[5, 261, 28, 292, 291, 4],⟨areaIndex (4,8,9),true,(140639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[243, 5, 289, 23, 316, 310, 25],⟨areaIndex (0,6,7),true,(30207/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[244, 1, 23, 294, 317, 311, 26],⟨areaIndex (0,6,8),true,(129467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[9, 69, 39, 293, 297, 18],⟨areaIndex (4,5,6),true,(52861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[242, 33, 285, 289, 27, 60],⟨areaIndex (1,2,7),true,(26057/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[243, 34, 286, 290, 24, 57],⟨areaIndex (2,6,7),true,(69477/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[244, 35, 287, 291, 16, 17],⟨areaIndex (4,5,7),false,(96071/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[245, 36, 288, 292, 285, 48, 3],⟨areaIndex (5,6,7),true,(109891/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(109891/1000000)⟩, ⟨areaIndex (4,5,7),false,(96071/200000)⟩, ⟨areaIndex (2,6,7),true,(69477/500000)⟩,
   ⟨areaIndex (1,2,7),true,(26057/200000)⟩, ⟨areaIndex (4,5,6),true,(52861/500000)⟩, ⟨areaIndex (0,6,8),true,(129467/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(30207/125000)⟩, ⟨areaIndex (4,8,9),true,(140639/1000000)⟩, ⟨areaIndex (4,5,8),true,(12073/100000)⟩,
   ⟨areaIndex (4,6,9),true,(388543/1000000)⟩, ⟨areaIndex (5,7,9),true,(122861/1000000)⟩, ⟨areaIndex (5,7,8),true,(3129/25000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[1, 11, 269, 8, 258, 33],⟨areaIndex (0,5,8),false,(522943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 12, 270, 9, 65, 64, 4],⟨areaIndex (1,2,8),true,(132277/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[242, 265, 9, 10, 56, 2, 264],⟨areaIndex (6,7,8),true,(25383/200000)⟩⟩, .regular ⟨.polynomial 53,[3, 265],⟨areaIndex (0,5,9),true,(709741/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[287, 15],⟨areaIndex (2,3,5),true,(72501/100000)⟩⟩, .regular ⟨.polynomial 57,[319, 10, 271],⟨areaIndex (0,5,8),true,(315467/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[12, 316, 268],⟨areaIndex (0,6,9),true,(53457/125000)⟩⟩, .regular ⟨.polynomial 82,[10, 310, 300],⟨areaIndex (1,2,3),true,(63257/200000)⟩⟩,
   .regular ⟨.polynomial 1,[6, 308, 296],⟨areaIndex (1,2,4),true,(225277/500000)⟩⟩, .regular ⟨.polynomial 2,[24, 307, 295],⟨areaIndex (1,2,5),true,(436201/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[303, 12, 48],⟨areaIndex (2,3,6),true,(216381/500000)⟩⟩, .regular ⟨.polynomial 60,[299, 31, 282],⟨areaIndex (2,4,6),true,(46637/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(46637/125000)⟩, ⟨areaIndex (2,3,6),true,(216381/500000)⟩, ⟨areaIndex (1,2,5),true,(436201/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(225277/500000)⟩, ⟨areaIndex (1,2,3),true,(63257/200000)⟩, ⟨areaIndex (0,6,9),true,(53457/125000)⟩,
   ⟨areaIndex (0,5,8),true,(315467/1000000)⟩, ⟨areaIndex (2,3,5),true,(72501/100000)⟩, ⟨areaIndex (0,5,9),true,(709741/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(25383/200000)⟩, ⟨areaIndex (1,2,8),true,(132277/500000)⟩, ⟨areaIndex (0,5,8),false,(522943/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 5,[301, 294, 24],⟨areaIndex (2,4,9),true,(343123/1000000)⟩⟩, .regular ⟨.polynomial 61,[65, 295, 23],⟨areaIndex (2,5,9),true,(21089/50000)⟩⟩,
   .regular ⟨.polynomial 63,[291, 56, 25],⟨areaIndex (3,5,7),true,(84517/250000)⟩⟩, .regular ⟨.polynomial 65,[23, 284, 26],⟨areaIndex (4,5,7),true,(33889/100000)⟩⟩,
   .regular ⟨.polynomial 66,[287, 285, 13],⟨areaIndex (4,6,7),true,(62583/200000)⟩⟩, .regular ⟨.polynomial 84,[9, 306, 8, 310, 263],⟨areaIndex (1,2,7),true,(5341/40000)⟩⟩,
   .regular ⟨.polynomial 85,[7, 307, 311, 6, 264],⟨areaIndex (2,6,7),true,(140319/1000000)⟩⟩, .regular ⟨.polynomial 68,[321, 288, 319, 3, 32],⟨areaIndex (4,5,8),true,(24171/200000)⟩⟩,
   .regular ⟨.polynomial 9,[324, 306, 318, 15, 273],⟨areaIndex (3,5,6),true,(44337/250000)⟩⟩, .regular ⟨.polynomial 69,[323, 21, 319, 5, 35],⟨areaIndex (4,5,6),true,(53011/500000)⟩⟩,
   .regular ⟨.polynomial 14,[337, 284, 332, 31, 277],⟨areaIndex (4,7,9),true,(157157/1000000)⟩⟩, .regular ⟨.polynomial 15,[19, 285, 333, 63, 278],⟨areaIndex (5,7,9),true,(61457/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(61457/500000)⟩, ⟨areaIndex (4,7,9),true,(157157/1000000)⟩, ⟨areaIndex (4,5,6),true,(53011/500000)⟩,
   ⟨areaIndex (3,5,6),true,(44337/250000)⟩, ⟨areaIndex (4,5,8),true,(24171/200000)⟩, ⟨areaIndex (2,6,7),true,(140319/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(5341/40000)⟩, ⟨areaIndex (4,6,7),true,(62583/200000)⟩, ⟨areaIndex (4,5,7),true,(33889/100000)⟩,
   ⟨areaIndex (3,5,7),true,(84517/250000)⟩, ⟨areaIndex (2,5,9),true,(21089/50000)⟩, ⟨areaIndex (2,4,9),true,(343123/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 72,[14, 17, 10, 347, 330, 338, 272],⟨areaIndex (0,2,6),true,(30847/125000)⟩⟩, .regular ⟨.polynomial 73,[342, 321, 34, 187, 18, 55, 282],⟨areaIndex (1,6,7),true,(61331/250000)⟩⟩,
   .regular ⟨.polynomial 19,[288, 346, 336, 14, 19, 315, 270],⟨areaIndex (0,6,7),true,(243929/1000000)⟩⟩, .regular ⟨.polynomial 75,[12, 315, 38, 55, 304, 316, 45],⟨areaIndex (3,7,8),true,(123927/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[305, 15, 291, 56, 52, 316, 46],⟨areaIndex (3,8,9),true,(70377/500000)⟩⟩, .regular ⟨.polynomial 24,[16, 327, 328, 315, 335, 7, 283],⟨areaIndex (5,6,9),true,(137021/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[356, 6, 333, 26, 192, 54, 278],⟨areaIndex (0,3,7),true,(3283/25000)⟩⟩, .regular ⟨.polynomial 30,[350, 293, 55, 4, 66, 31, 287],⟨areaIndex (3,6,7),true,(202803/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[60, 294, 321, 48, 325, 41, 274],⟨areaIndex (3,4,7),true,(153157/1000000)⟩⟩, .regular ⟨.polynomial 77,[24, 44, 335, 316, 23, 302, 51],⟨areaIndex (1,7,8),true,(201171/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 344, 308],⟨areaIndex (0,3,9),true,(7933/25000)⟩⟩, .regular ⟨.polynomial 78,[349, 8, 35],⟨areaIndex (0,5,7),true,(22341/50000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(22341/50000)⟩, ⟨areaIndex (0,3,9),true,(7933/25000)⟩, ⟨areaIndex (1,7,8),true,(201171/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(153157/1000000)⟩, ⟨areaIndex (3,6,7),true,(202803/1000000)⟩, ⟨areaIndex (0,3,7),true,(3283/25000)⟩,
   ⟨areaIndex (5,6,9),true,(137021/1000000)⟩, ⟨areaIndex (3,8,9),true,(70377/500000)⟩, ⟨areaIndex (3,7,8),true,(123927/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(243929/1000000)⟩, ⟨areaIndex (1,6,7),true,(61331/250000)⟩, ⟨areaIndex (0,2,6),true,(30847/125000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 34,[292, 346, 12],⟨areaIndex (0,5,7),false,(664223/1000000)⟩⟩, .regular ⟨.polynomial 35,[10, 347, 299],⟨areaIndex (0,6,9),true,(429929/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[20, 341, 331],⟨areaIndex (1,2,3),true,(12781/40000)⟩⟩, .regular ⟨.polynomial 39,[339, 5, 308],⟨areaIndex (1,4,7),true,(387171/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 336, 301],⟨areaIndex (1,8,9),true,(387171/1000000)⟩⟩, .regular ⟨.polynomial 42,[334, 330, 8],⟨areaIndex (2,3,4),true,(339157/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[335, 23, 10],⟨areaIndex (2,3,6),true,(218061/500000)⟩⟩, .regular ⟨.polynomial 44,[332, 325, 20],⟨areaIndex (2,4,9),true,(343157/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[25, 326, 306],⟨areaIndex (2,6,9),true,(326319/1000000)⟩⟩, .regular ⟨.polynomial 47,[322, 16, 308],⟨areaIndex (3,5,9),true,(163377/500000)⟩⟩,
   .regular ⟨.polynomial 48,[26, 315, 57],⟨areaIndex (4,5,7),true,(67803/200000)⟩⟩, .regular ⟨.polynomial 87,[48, 205, 23],⟨areaIndex (4,5,9),false,(334261/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(334261/500000)⟩, ⟨areaIndex (4,5,7),true,(67803/200000)⟩, ⟨areaIndex (3,5,9),true,(163377/500000)⟩,
   ⟨areaIndex (2,6,9),true,(326319/1000000)⟩, ⟨areaIndex (2,4,9),true,(343157/1000000)⟩, ⟨areaIndex (2,3,6),true,(218061/500000)⟩,
   ⟨areaIndex (2,3,4),true,(339157/1000000)⟩, ⟨areaIndex (1,8,9),true,(387171/1000000)⟩, ⟨areaIndex (1,4,7),true,(387171/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(12781/40000)⟩, ⟨areaIndex (0,6,9),true,(429929/1000000)⟩, ⟨areaIndex (0,5,7),false,(664223/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 49,[28, 55, 311],⟨areaIndex (4,5,9),true,(177247/500000)⟩⟩, .support 80 ⟨areaIndex (4,6,7), areaIndex (1,4,7), areaIndex (1,4,6), (1023/1000)⟩ [32, 62] ⟨areaIndex (1,4,6),true,(3519/25000)⟩,
   .support 81 ⟨areaIndex (2,6,9), areaIndex (2,8,9), areaIndex (2,6,8), (1023/1000)⟩ [5, 220] ⟨areaIndex (2,6,8),true,(188931/1000000)⟩, .regular ⟨.polynomial 51,[46],⟨areaIndex (3,4,5),false,(27499/100000)⟩⟩,
   .regular ⟨.polynomial 52,[10],⟨areaIndex (2,4,5),false,(660843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[313, 339, 367, 28, 368, 9, 4],⟨areaIndex (4,6,9),true,(194407/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,3,9, true⟩,[53, 320, 59, 368, 19, 8, 25],⟨areaIndex (3,6,9),true,(218203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[311, 25, 17, 369, 382, 45, 361],⟨areaIndex (1,2,6),true,(130323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[312, 32, 366, 20, 380, 304],⟨areaIndex (1,5,7),false,(7039/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[312, 319, 367, 30, 382, 7, 307],⟨areaIndex (1,4,7),false,(281379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[313, 320, 368, 31, 373, 4],⟨areaIndex (4,7,9),true,(39299/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[314, 321, 369, 32, 53, 325, 322],⟨areaIndex (5,7,8),true,(7831/62500)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(7831/62500)⟩, ⟨areaIndex (4,7,9),true,(39299/250000)⟩, ⟨areaIndex (1,4,7),false,(281379/500000)⟩,
   ⟨areaIndex (1,5,7),false,(7039/10000)⟩, ⟨areaIndex (1,2,6),true,(130323/500000)⟩, ⟨areaIndex (3,6,9),true,(218203/1000000)⟩,
   ⟨areaIndex (4,6,9),true,(194407/500000)⟩, ⟨areaIndex (2,4,5),false,(660843/1000000)⟩, ⟨areaIndex (3,4,5),false,(27499/100000)⟩,
   ⟨areaIndex (2,6,8),true,(188931/1000000)⟩, ⟨areaIndex (1,4,6),true,(3519/25000)⟩, ⟨areaIndex (4,5,9),true,(177247/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[313, 346, 358, 4, 359, 16, 11],⟨areaIndex (4,6,9),true,(194509/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,5, false⟩,[3, 330, 27, 361, 363, 14],⟨areaIndex (4,5,8),true,(15111/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[4, 331, 28, 362, 361, 3],⟨areaIndex (4,8,9),true,(70333/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[313, 4, 359, 23, 386, 380, 25],⟨areaIndex (0,6,7),true,(246097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[314, 1, 23, 364, 387, 381, 26],⟨areaIndex (0,6,8),true,(64887/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[8, 65, 39, 363, 367, 18],⟨areaIndex (4,5,6),true,(106067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[312, 33, 355, 359, 27, 57],⟨areaIndex (1,2,7),true,(134089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[313, 34, 356, 360, 24, 55],⟨areaIndex (2,6,7),true,(17613/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[314, 35, 357, 361, 15, 16],⟨areaIndex (4,5,7),false,(119647/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[315, 36, 358, 362, 355, 48, 3],⟨areaIndex (5,6,7),true,(54981/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[1, 10, 339, 8, 328, 33],⟨areaIndex (0,5,8),false,(522321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 11, 340, 9, 62, 61, 4],⟨areaIndex (1,2,8),true,(275647/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(275647/1000000)⟩, ⟨areaIndex (0,5,8),false,(522321/1000000)⟩, ⟨areaIndex (5,6,7),true,(54981/500000)⟩,
   ⟨areaIndex (4,5,7),false,(119647/250000)⟩, ⟨areaIndex (2,6,7),true,(17613/125000)⟩, ⟨areaIndex (1,2,7),true,(134089/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(106067/1000000)⟩, ⟨areaIndex (0,6,8),true,(64887/500000)⟩, ⟨areaIndex (0,6,7),true,(246097/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(70333/500000)⟩, ⟨areaIndex (4,5,8),true,(15111/125000)⟩, ⟨areaIndex (4,6,9),true,(194509/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[24, 335, 9, 10, 55, 2, 334],⟨areaIndex (6,7,8),true,(63581/500000)⟩⟩, .regular ⟨.polynomial 53,[3, 335],⟨areaIndex (0,5,9),true,(177453/250000)⟩⟩,
   .regular ⟨.polynomial 55,[357, 14],⟨areaIndex (2,3,5),true,(362573/500000)⟩⟩, .regular ⟨.polynomial 56,[389, 11, 5],⟨areaIndex (0,5,7),true,(449059/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[390, 11, 342],⟨areaIndex (0,5,8),true,(157887/500000)⟩⟩, .regular ⟨.polynomial 58,[13, 387, 339],⟨areaIndex (0,6,9),true,(432097/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[11, 381, 371],⟨areaIndex (1,2,3),true,(320089/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 379, 367],⟨areaIndex (1,2,4),true,(461647/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[24, 378, 366],⟨areaIndex (1,2,5),true,(223323/500000)⟩⟩, .regular ⟨.polynomial 83,[374, 13, 49],⟨areaIndex (2,3,6),true,(436707/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[370, 31, 353],⟨areaIndex (2,4,6),true,(374931/1000000)⟩⟩, .regular ⟨.polynomial 5,[372, 365, 24],⟨areaIndex (2,4,9),true,(85799/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(85799/250000)⟩, ⟨areaIndex (2,4,6),true,(374931/1000000)⟩, ⟨areaIndex (2,3,6),true,(436707/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(223323/500000)⟩, ⟨areaIndex (1,2,4),true,(461647/1000000)⟩, ⟨areaIndex (1,2,3),true,(320089/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(432097/1000000)⟩, ⟨areaIndex (0,5,8),true,(157887/500000)⟩, ⟨areaIndex (0,5,7),true,(449059/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(362573/500000)⟩, ⟨areaIndex (0,5,9),true,(177453/250000)⟩, ⟨areaIndex (6,7,8),true,(63581/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 63,[361, 56, 24],⟨areaIndex (3,5,7),true,(342223/1000000)⟩⟩, .regular ⟨.polynomial 65,[23, 354, 25],⟨areaIndex (4,5,7),true,(21199/62500)⟩⟩,
   .regular ⟨.polynomial 66,[357, 355, 13],⟨areaIndex (4,6,7),true,(156581/500000)⟩⟩, .regular ⟨.polynomial 84,[8, 376, 7, 380, 333],⟨areaIndex (1,2,7),true,(136119/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[6, 377, 381, 5, 334],⟨areaIndex (2,6,7),true,(70663/500000)⟩⟩, .regular ⟨.polynomial 68,[391, 358, 389, 3, 31],⟨areaIndex (4,5,8),true,(30229/250000)⟩⟩,
   .regular ⟨.polynomial 9,[394, 376, 388, 15, 343],⟨areaIndex (3,5,6),true,(35473/200000)⟩⟩, .regular ⟨.polynomial 69,[393, 21, 389, 5, 34],⟨areaIndex (4,5,6),true,(106129/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[407, 354, 402, 31, 347],⟨areaIndex (4,7,9),true,(78613/500000)⟩⟩, .regular ⟨.polynomial 15,[19, 355, 403, 63, 348],⟨areaIndex (5,7,9),true,(61469/500000)⟩⟩,
   .regular ⟨.polynomial 73,[411, 390, 33, 256, 16, 54, 351],⟨areaIndex (1,6,7),true,(251261/1000000)⟩⟩, .regular ⟨.polynomial 75,[10, 383, 35, 53, 372, 384, 42],⟨areaIndex (3,7,8),true,(7847/62500)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(7847/62500)⟩, ⟨areaIndex (1,6,7),true,(251261/1000000)⟩, ⟨areaIndex (5,7,9),true,(61469/500000)⟩,
   ⟨areaIndex (4,7,9),true,(78613/500000)⟩, ⟨areaIndex (4,5,6),true,(106129/1000000)⟩, ⟨areaIndex (3,5,6),true,(35473/200000)⟩,
   ⟨areaIndex (4,5,8),true,(30229/250000)⟩, ⟨areaIndex (2,6,7),true,(70663/500000)⟩, ⟨areaIndex (1,2,7),true,(136119/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(156581/500000)⟩, ⟨areaIndex (4,5,7),true,(21199/62500)⟩, ⟨areaIndex (3,5,7),true,(342223/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 21,[373, 12, 359, 54, 50, 384, 43],⟨areaIndex (3,8,9),true,(14201/100000)⟩⟩, .regular ⟨.polynomial 24,[13, 395, 396, 383, 403, 5, 351],⟨areaIndex (5,6,9),true,(137043/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[424, 4, 401, 24, 260, 52, 346],⟨areaIndex (0,3,7),true,(131623/1000000)⟩⟩, .regular ⟨.polynomial 30,[418, 361, 53, 35, 64, 29, 355],⟨areaIndex (3,6,7),true,(204341/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[58, 362, 389, 45, 393, 39, 342],⟨areaIndex (3,4,7),true,(6163/40000)⟩⟩, .regular ⟨.polynomial 77,[21, 41, 403, 384, 20, 370, 48],⟨areaIndex (1,7,8),true,(205621/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 412, 376],⟨areaIndex (0,3,9),true,(317623/1000000)⟩⟩, .regular ⟨.polynomial 34,[359, 413, 9],⟨areaIndex (0,5,7),false,(664199/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[16, 407, 397],⟨areaIndex (1,2,3),true,(322119/1000000)⟩⟩, .regular ⟨.polynomial 39,[405, 3, 374],⟨areaIndex (1,4,7),true,(391621/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[4, 402, 367],⟨areaIndex (1,8,9),true,(391621/1000000)⟩⟩, .regular ⟨.polynomial 42,[400, 396, 6],⟨areaIndex (2,3,4),true,(13603/40000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(13603/40000)⟩, ⟨areaIndex (1,8,9),true,(391621/1000000)⟩, ⟨areaIndex (1,4,7),true,(391621/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(322119/1000000)⟩, ⟨areaIndex (0,5,7),false,(664199/1000000)⟩, ⟨areaIndex (0,3,9),true,(317623/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(205621/1000000)⟩, ⟨areaIndex (3,4,7),true,(6163/40000)⟩, ⟨areaIndex (3,6,7),true,(204341/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(131623/1000000)⟩, ⟨areaIndex (5,6,9),true,(137043/1000000)⟩, ⟨areaIndex (3,8,9),true,(14201/100000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 79,[401, 19, 8],⟨areaIndex (2,3,6),true,(438667/1000000)⟩⟩, .regular ⟨.polynomial 44,[398, 391, 16],⟨areaIndex (2,4,9),true,(171613/500000)⟩⟩,
   .regular ⟨.polynomial 46,[21, 392, 372],⟨areaIndex (2,6,9),true,(163663/500000)⟩⟩, .regular ⟨.polynomial 47,[388, 14, 374],⟨areaIndex (3,5,9),true,(32801/100000)⟩⟩,
   .regular ⟨.polynomial 48,[22, 381, 52],⟨areaIndex (4,5,7),true,(84803/250000)⟩⟩, .regular ⟨.polynomial 87,[44, 271, 19],⟨areaIndex (4,5,9),false,(666731/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[24, 51, 377],⟨areaIndex (4,5,9),true,(177291/500000)⟩⟩, .support 80 ⟨areaIndex (4,6,7), areaIndex (1,4,7), areaIndex (1,4,6), (1023/1000)⟩ [28, 57] ⟨areaIndex (1,4,6),true,(140889/1000000)⟩,
   .support 81 ⟨areaIndex (2,6,9), areaIndex (2,8,9), areaIndex (2,6,8), (1023/1000)⟩ [5, 286] ⟨areaIndex (2,6,8),true,(94757/500000)⟩, .regular ⟨.polynomial 51,[42],⟨areaIndex (3,4,5),false,(137427/500000)⟩⟩,
   .regular ⟨.polynomial 52,[10],⟨areaIndex (2,4,5),false,(26397/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,3,9, true⟩,[48, 385, 54, 433, 16, 7, 22],⟨areaIndex (3,6,9),true,(219491/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(219491/1000000)⟩, ⟨areaIndex (2,4,5),false,(26397/40000)⟩, ⟨areaIndex (3,4,5),false,(137427/500000)⟩,
   ⟨areaIndex (2,6,8),true,(94757/500000)⟩, ⟨areaIndex (1,4,6),true,(140889/1000000)⟩, ⟨areaIndex (4,5,9),true,(177291/500000)⟩,
   ⟨areaIndex (4,5,9),false,(666731/1000000)⟩, ⟨areaIndex (4,5,7),true,(84803/250000)⟩, ⟨areaIndex (3,5,9),true,(32801/100000)⟩,
   ⟨areaIndex (2,6,9),true,(163663/500000)⟩, ⟨areaIndex (2,4,9),true,(171613/500000)⟩, ⟨areaIndex (2,3,6),true,(438667/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[376, 22, 42, 434, 447, 39, 426],⟨areaIndex (1,2,6),true,(266619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[377, 27, 431, 45, 445, 369],⟨areaIndex (1,5,7),false,(10998/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[377, 384, 432, 58, 447, 6, 372],⟨areaIndex (1,4,7),false,(28137/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[378, 385, 433, 59, 46, 389, 386],⟨areaIndex (5,7,8),true,(125341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[377, 410, 422, 3, 423, 14, 9],⟨areaIndex (4,6,9),true,(389173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,5, false⟩,[2, 394, 23, 425, 427, 12],⟨areaIndex (4,5,8),true,(4837/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[3, 395, 24, 426, 425, 33],⟨areaIndex (4,8,9),true,(35169/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[377, 34, 423, 21, 450, 444, 49],⟨areaIndex (0,6,7),true,(248853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[378, 1, 21, 428, 451, 445, 50],⟨areaIndex (0,6,8),true,(130011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[7, 59, 34, 427, 431, 16],⟨areaIndex (4,5,6),true,(106137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[376, 29, 419, 423, 25, 50],⟨areaIndex (1,2,7),true,(136473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[377, 30, 420, 424, 22, 48],⟨areaIndex (2,6,7),true,(141667/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(141667/1000000)⟩, ⟨areaIndex (1,2,7),true,(136473/1000000)⟩, ⟨areaIndex (4,5,6),true,(106137/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(130011/1000000)⟩, ⟨areaIndex (0,6,7),true,(248853/1000000)⟩, ⟨areaIndex (4,8,9),true,(35169/250000)⟩,
   ⟨areaIndex (4,5,8),true,(4837/40000)⟩, ⟨areaIndex (4,6,9),true,(389173/1000000)⟩, ⟨areaIndex (5,7,8),true,(125341/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(28137/50000)⟩, ⟨areaIndex (1,5,7),false,(10998/15625)⟩, ⟨areaIndex (1,2,6),true,(266619/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[378, 31, 421, 425, 13, 14],⟨areaIndex (4,5,7),false,(238983/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[379, 32, 422, 426, 419, 42, 3],⟨areaIndex (5,6,7),true,(109977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[1, 10, 403, 8, 392, 30],⟨areaIndex (0,5,8),false,(522119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 11, 404, 9, 55, 54, 4],⟨areaIndex (1,2,8),true,(282097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[22, 399, 9, 10, 49, 2, 398],⟨areaIndex (6,7,8),true,(127291/1000000)⟩⟩, .regular ⟨.polynomial 53,[3, 399],⟨areaIndex (0,5,9),true,(709827/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[421, 14],⟨areaIndex (2,3,5),true,(725191/1000000)⟩⟩, .regular ⟨.polynomial 56,[453, 11, 5],⟨areaIndex (0,5,7),true,(45183/100000)⟩⟩,
   .regular ⟨.polynomial 57,[454, 11, 406],⟨areaIndex (0,5,8),true,(316011/1000000)⟩⟩, .regular ⟨.polynomial 58,[13, 451, 403],⟨areaIndex (0,6,9),true,(434853/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[11, 445, 435],⟨areaIndex (1,2,3),true,(322473/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 443, 431],⟨areaIndex (1,2,4),true,(468097/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(468097/1000000)⟩, ⟨areaIndex (1,2,3),true,(322473/1000000)⟩, ⟨areaIndex (0,6,9),true,(434853/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(316011/1000000)⟩, ⟨areaIndex (0,5,7),true,(45183/100000)⟩, ⟨areaIndex (2,3,5),true,(725191/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(709827/1000000)⟩, ⟨areaIndex (6,7,8),true,(127291/1000000)⟩, ⟨areaIndex (1,2,8),true,(282097/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(522119/1000000)⟩, ⟨areaIndex (5,6,7),true,(109977/1000000)⟩, ⟨areaIndex (4,5,7),false,(238983/500000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 2,[23, 442, 430],⟨areaIndex (1,2,5),true,(452619/1000000)⟩⟩, .regular ⟨.polynomial 83,[438, 13, 45],⟨areaIndex (2,3,6),true,(13719/31250)⟩⟩,
   .regular ⟨.polynomial 60,[434, 29, 417],⟨areaIndex (2,4,6),true,(187757/500000)⟩⟩, .regular ⟨.polynomial 63,[424, 51, 23],⟨areaIndex (3,5,7),true,(343893/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[22, 417, 24],⟨areaIndex (4,5,7),true,(169633/500000)⟩⟩, .regular ⟨.polynomial 66,[420, 418, 12],⟨areaIndex (4,6,7),true,(313291/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[7, 439, 6, 443, 396],⟨areaIndex (1,2,7),true,(137657/1000000)⟩⟩, .regular ⟨.polynomial 85,[5, 440, 444, 4, 397],⟨areaIndex (2,6,7),true,(35457/250000)⟩⟩,
   .regular ⟨.polynomial 68,[454, 421, 452, 3, 29],⟨areaIndex (4,5,8),true,(60467/500000)⟩⟩, .regular ⟨.polynomial 9,[457, 439, 451, 14, 406],⟨areaIndex (3,5,6),true,(17737/100000)⟩⟩,
   .regular ⟨.polynomial 69,[456, 20, 452, 5, 32],⟨areaIndex (4,5,6),true,(13269/125000)⟩⟩, .regular ⟨.polynomial 14,[470, 417, 465, 30, 410],⟨areaIndex (4,7,9),true,(2457/15625)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(2457/15625)⟩, ⟨areaIndex (4,5,6),true,(13269/125000)⟩, ⟨areaIndex (3,5,6),true,(17737/100000)⟩,
   ⟨areaIndex (4,5,8),true,(60467/500000)⟩, ⟨areaIndex (2,6,7),true,(35457/250000)⟩, ⟨areaIndex (1,2,7),true,(137657/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(313291/1000000)⟩, ⟨areaIndex (4,5,7),true,(169633/500000)⟩, ⟨areaIndex (3,5,7),true,(343893/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(187757/500000)⟩, ⟨areaIndex (2,3,6),true,(13719/31250)⟩, ⟨areaIndex (1,2,5),true,(452619/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 15,[18, 418, 466, 58, 411],⟨areaIndex (5,7,9),true,(122943/1000000)⟩⟩, .regular ⟨.polynomial 73,[474, 453, 32, 319, 15, 51, 414],⟨areaIndex (1,6,7),true,(254693/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[10, 446, 34, 50, 435, 447, 39],⟨areaIndex (3,7,8),true,(1577/12500)⟩⟩, .regular ⟨.polynomial 21,[436, 49, 422, 51, 47, 447, 40],⟨areaIndex (3,8,9),true,(142519/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[50, 458, 459, 446, 466, 5, 414],⟨areaIndex (5,6,9),true,(137049/1000000)⟩⟩, .regular ⟨.polynomial 25,[487, 4, 464, 23, 323, 49, 409],⟨areaIndex (0,3,7),true,(131779/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[481, 424, 50, 34, 59, 28, 418],⟨areaIndex (3,6,7),true,(102881/500000)⟩⟩, .regular ⟨.polynomial 76,[55, 425, 452, 43, 456, 38, 405],⟨areaIndex (3,4,7),true,(154459/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[20, 40, 466, 447, 19, 433, 45],⟨areaIndex (1,7,8),true,(41601/200000)⟩⟩, .regular ⟨.polynomial 31,[3, 475, 439],⟨areaIndex (0,3,9),true,(317779/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[422, 476, 9],⟨areaIndex (0,5,7),false,(332097/500000)⟩⟩, .regular ⟨.polynomial 86,[16, 470, 460],⟨areaIndex (1,2,3),true,(323657/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(323657/1000000)⟩, ⟨areaIndex (0,5,7),false,(332097/500000)⟩, ⟨areaIndex (0,3,9),true,(317779/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(41601/200000)⟩, ⟨areaIndex (3,4,7),true,(154459/1000000)⟩, ⟨areaIndex (3,6,7),true,(102881/500000)⟩,
   ⟨areaIndex (0,3,7),true,(131779/1000000)⟩, ⟨areaIndex (5,6,9),true,(137049/1000000)⟩, ⟨areaIndex (3,8,9),true,(142519/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(1577/12500)⟩, ⟨areaIndex (1,6,7),true,(254693/1000000)⟩, ⟨areaIndex (5,7,9),true,(122943/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 39,[468, 3, 437],⟨areaIndex (1,4,7),true,(78801/200000)⟩⟩, .regular ⟨.polynomial 41,[4, 465, 430],⟨areaIndex (1,8,9),true,(78801/200000)⟩⟩,
   .regular ⟨.polynomial 42,[463, 459, 6],⟨areaIndex (2,3,4),true,(340459/1000000)⟩⟩, .regular ⟨.polynomial 79,[464, 19, 8],⟨areaIndex (2,3,6),true,(44059/100000)⟩⟩,
   .regular ⟨.polynomial 44,[461, 454, 16],⟨areaIndex (2,4,9),true,(21453/62500)⟩⟩, .regular ⟨.polynomial 46,[21, 455, 435],⟨areaIndex (2,6,9),true,(81957/250000)⟩⟩,
   .regular ⟨.polynomial 47,[451, 14, 437],⟨areaIndex (3,5,9),true,(328519/1000000)⟩⟩, .regular ⟨.polynomial 48,[22, 444, 51],⟨areaIndex (4,5,7),true,(13571/40000)⟩⟩,
   .regular ⟨.polynomial 87,[43, 334, 19],⟨areaIndex (4,5,9),false,(83263/125000)⟩⟩, .regular ⟨.polynomial 49,[24, 50, 440],⟨areaIndex (4,5,9),true,(35461/100000)⟩⟩,
   .support 80 ⟨areaIndex (4,6,7), areaIndex (1,4,7), areaIndex (1,4,6), (1023/1000)⟩ [28, 55] ⟨areaIndex (1,4,6),true,(140953/1000000)⟩, .support 81 ⟨areaIndex (2,6,9), areaIndex (2,8,9), areaIndex (2,6,8), (1023/1000)⟩ [5, 349] ⟨areaIndex (2,6,8),true,(37961/200000)⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(37961/200000)⟩, ⟨areaIndex (1,4,6),true,(140953/1000000)⟩, ⟨areaIndex (4,5,9),true,(35461/100000)⟩,
   ⟨areaIndex (4,5,9),false,(83263/125000)⟩, ⟨areaIndex (4,5,7),true,(13571/40000)⟩, ⟨areaIndex (3,5,9),true,(328519/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(81957/250000)⟩, ⟨areaIndex (2,4,9),true,(21453/62500)⟩, ⟨areaIndex (2,3,6),true,(44059/100000)⟩,
   ⟨areaIndex (2,3,4),true,(340459/1000000)⟩, ⟨areaIndex (1,8,9),true,(78801/200000)⟩, ⟨areaIndex (1,4,7),true,(78801/200000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 51,[41],⟨areaIndex (3,4,5),false,(274809/1000000)⟩⟩, .regular ⟨.polynomial 52,[10],⟨areaIndex (2,4,5),false,(659541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,3,9, true⟩,[47, 448, 53, 496, 16, 7, 22],⟨areaIndex (3,6,9),true,(220051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[439, 22, 41, 497, 510, 38, 489],⟨areaIndex (1,2,6),true,(135339/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[440, 27, 494, 44, 508, 432],⟨areaIndex (1,5,7),false,(351933/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[440, 447, 495, 57, 510, 6, 435],⟨areaIndex (1,4,7),false,(56273/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[441, 448, 496, 58, 45, 452, 449],⟨areaIndex (5,7,8),true,(1003/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[440, 473, 485, 3, 486, 14, 9],⟨areaIndex (4,6,9),true,(194627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,5, false⟩,[2, 457, 23, 488, 490, 12],⟨areaIndex (4,5,8),true,(120937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[3, 458, 24, 489, 488, 33],⟨areaIndex (4,8,9),true,(70341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[440, 34, 486, 21, 513, 507, 48],⟨areaIndex (0,6,7),true,(62769/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[441, 1, 21, 491, 514, 508, 49],⟨areaIndex (0,6,8),true,(16289/125000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(16289/125000)⟩, ⟨areaIndex (0,6,7),true,(62769/250000)⟩, ⟨areaIndex (4,8,9),true,(70341/500000)⟩,
   ⟨areaIndex (4,5,8),true,(120937/1000000)⟩, ⟨areaIndex (4,6,9),true,(194627/500000)⟩, ⟨areaIndex (5,7,8),true,(1003/8000)⟩,
   ⟨areaIndex (1,4,7),false,(56273/100000)⟩, ⟨areaIndex (1,5,7),false,(351933/500000)⟩, ⟨areaIndex (1,2,6),true,(135339/500000)⟩,
   ⟨areaIndex (3,6,9),true,(220051/1000000)⟩, ⟨areaIndex (2,4,5),false,(659541/1000000)⟩, ⟨areaIndex (3,4,5),false,(274809/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[7, 58, 34, 490, 494, 16],⟨areaIndex (4,5,6),true,(53077/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[439, 29, 482, 486, 25, 49],⟨areaIndex (1,2,7),true,(17233/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[440, 30, 483, 487, 22, 47],⟨areaIndex (2,6,7),true,(142103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[441, 31, 484, 488, 13, 14],⟨areaIndex (4,5,7),false,(119427/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[442, 32, 485, 489, 482, 42, 3],⟨areaIndex (5,6,7),true,(109981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[1, 10, 466, 8, 455, 30],⟨areaIndex (0,5,8),false,(130509/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 11, 467, 9, 54, 53, 4],⟨areaIndex (1,2,8),true,(28581/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[22, 462, 9, 10, 49, 2, 461],⟨areaIndex (6,7,8),true,(63671/500000)⟩⟩,
   .regular ⟨.polynomial 53,[3, 462],⟨areaIndex (0,5,9),true,(709831/1000000)⟩⟩, .regular ⟨.polynomial 55,[484, 14],⟨areaIndex (2,3,5),true,(29009/40000)⟩⟩,
   .regular ⟨.polynomial 56,[516, 11, 5],⟨areaIndex (0,5,7),true,(454057/1000000)⟩⟩, .regular ⟨.polynomial 57,[517, 11, 469],⟨areaIndex (0,5,8),true,(39539/125000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(39539/125000)⟩, ⟨areaIndex (0,5,7),true,(454057/1000000)⟩, ⟨areaIndex (2,3,5),true,(29009/40000)⟩,
   ⟨areaIndex (0,5,9),true,(709831/1000000)⟩, ⟨areaIndex (6,7,8),true,(63671/500000)⟩, ⟨areaIndex (1,2,8),true,(28581/100000)⟩,
   ⟨areaIndex (0,5,8),false,(130509/250000)⟩, ⟨areaIndex (5,6,7),true,(109981/1000000)⟩, ⟨areaIndex (4,5,7),false,(119427/250000)⟩,
   ⟨areaIndex (2,6,7),true,(142103/1000000)⟩, ⟨areaIndex (1,2,7),true,(17233/125000)⟩, ⟨areaIndex (4,5,6),true,(53077/500000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 58,[13, 514, 466],⟨areaIndex (0,6,9),true,(109269/250000)⟩⟩, .regular ⟨.polynomial 82,[11, 508, 498],⟨areaIndex (1,2,3),true,(40483/125000)⟩⟩,
   .regular ⟨.polynomial 1,[7, 506, 494],⟨areaIndex (1,2,4),true,(47181/100000)⟩⟩, .regular ⟨.polynomial 2,[23, 505, 493],⟨areaIndex (1,2,5),true,(228339/500000)⟩⟩,
   .regular ⟨.polynomial 83,[501, 13, 45],⟨areaIndex (2,3,6),true,(88173/200000)⟩⟩, .regular ⟨.polynomial 60,[497, 29, 480],⟨areaIndex (2,4,6),true,(75161/200000)⟩⟩,
   .regular ⟨.polynomial 63,[487, 51, 23],⟨areaIndex (3,5,7),true,(68907/200000)⟩⟩, .regular ⟨.polynomial 65,[22, 480, 24],⟨areaIndex (4,5,7),true,(21207/62500)⟩⟩,
   .regular ⟨.polynomial 66,[483, 481, 12],⟨areaIndex (4,6,7),true,(156671/500000)⟩⟩, .regular ⟨.polynomial 84,[7, 502, 6, 506, 459],⟨areaIndex (1,2,7),true,(69273/500000)⟩⟩,
   .regular ⟨.polynomial 85,[5, 503, 507, 4, 460],⟨areaIndex (2,6,7),true,(71101/500000)⟩⟩, .regular ⟨.polynomial 68,[517, 484, 515, 3, 29],⟨areaIndex (4,5,8),true,(120943/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(120943/1000000)⟩, ⟨areaIndex (2,6,7),true,(71101/500000)⟩, ⟨areaIndex (1,2,7),true,(69273/500000)⟩,
   ⟨areaIndex (4,6,7),true,(156671/500000)⟩, ⟨areaIndex (4,5,7),true,(21207/62500)⟩, ⟨areaIndex (3,5,7),true,(68907/200000)⟩,
   ⟨areaIndex (2,4,6),true,(75161/200000)⟩, ⟨areaIndex (2,3,6),true,(88173/200000)⟩, ⟨areaIndex (1,2,5),true,(228339/500000)⟩,
   ⟨areaIndex (1,2,4),true,(47181/100000)⟩, ⟨areaIndex (1,2,3),true,(40483/125000)⟩, ⟨areaIndex (0,6,9),true,(109269/250000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 9,[520, 502, 514, 14, 469],⟨areaIndex (3,5,6),true,(88687/500000)⟩⟩, .regular ⟨.polynomial 69,[519, 20, 515, 5, 32],⟨areaIndex (4,5,6),true,(106161/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[533, 480, 528, 30, 473],⟨areaIndex (4,7,9),true,(7863/50000)⟩⟩, .regular ⟨.polynomial 15,[18, 481, 529, 58, 474],⟨areaIndex (5,7,9),true,(24589/200000)⟩⟩,
   .regular ⟨.polynomial 73,[537, 516, 32, 382, 15, 51, 477],⟨areaIndex (1,6,7),true,(64219/250000)⟩⟩, .regular ⟨.polynomial 75,[10, 509, 34, 50, 498, 510, 39],⟨areaIndex (3,7,8),true,(63207/500000)⟩⟩,
   .regular ⟨.polynomial 21,[499, 49, 485, 51, 47, 510, 40],⟨areaIndex (3,8,9),true,(142731/1000000)⟩⟩, .regular ⟨.polynomial 24,[50, 521, 522, 509, 529, 5, 477],⟨areaIndex (5,6,9),true,(137053/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[550, 4, 527, 23, 386, 49, 472],⟨areaIndex (0,3,7),true,(65921/500000)⟩⟩, .regular ⟨.polynomial 30,[544, 487, 50, 34, 59, 28, 481],⟨areaIndex (3,6,7),true,(206757/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[55, 488, 515, 43, 519, 38, 468],⟨areaIndex (3,4,7),true,(77313/500000)⟩⟩, .regular ⟨.polynomial 77,[20, 40, 529, 510, 19, 496, 45],⟨areaIndex (1,7,8),true,(52357/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(52357/250000)⟩, ⟨areaIndex (3,4,7),true,(77313/500000)⟩, ⟨areaIndex (3,6,7),true,(206757/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(65921/500000)⟩, ⟨areaIndex (5,6,9),true,(137053/1000000)⟩, ⟨areaIndex (3,8,9),true,(142731/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(63207/500000)⟩, ⟨areaIndex (1,6,7),true,(64219/250000)⟩, ⟨areaIndex (5,7,9),true,(24589/200000)⟩,
   ⟨areaIndex (4,7,9),true,(7863/50000)⟩, ⟨areaIndex (4,5,6),true,(106161/1000000)⟩, ⟨areaIndex (3,5,6),true,(88687/500000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 31,[3, 538, 502],⟨areaIndex (0,3,9),true,(158921/500000)⟩⟩, .regular ⟨.polynomial 34,[485, 539, 9],⟨areaIndex (0,5,7),false,(10378/15625)⟩⟩,
   .regular ⟨.polynomial 86,[16, 533, 523],⟨areaIndex (1,2,3),true,(162273/500000)⟩⟩, .regular ⟨.polynomial 39,[531, 3, 500],⟨areaIndex (1,4,7),true,(98857/250000)⟩⟩,
   .regular ⟨.polynomial 41,[4, 528, 493],⟨areaIndex (1,8,9),true,(98857/250000)⟩⟩, .regular ⟨.polynomial 42,[526, 522, 6],⟨areaIndex (2,3,4),true,(170313/500000)⟩⟩,
   .regular ⟨.polynomial 79,[527, 19, 8],⟨areaIndex (2,3,6),true,(441959/1000000)⟩⟩, .regular ⟨.polynomial 44,[524, 517, 16],⟨areaIndex (2,4,9),true,(17163/50000)⟩⟩,
   .regular ⟨.polynomial 46,[21, 518, 498],⟨areaIndex (2,6,9),true,(164101/500000)⟩⟩, .regular ⟨.polynomial 47,[514, 14, 500],⟨areaIndex (3,5,9),true,(328731/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[22, 507, 51],⟨areaIndex (4,5,7),true,(169659/500000)⟩⟩, .regular ⟨.polynomial 87,[43, 397, 19],⟨areaIndex (4,5,9),false,(166461/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(166461/250000)⟩, ⟨areaIndex (4,5,7),true,(169659/500000)⟩, ⟨areaIndex (3,5,9),true,(328731/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(164101/500000)⟩, ⟨areaIndex (2,4,9),true,(17163/50000)⟩, ⟨areaIndex (2,3,6),true,(441959/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(170313/500000)⟩, ⟨areaIndex (1,8,9),true,(98857/250000)⟩, ⟨areaIndex (1,4,7),true,(98857/250000)⟩,
   ⟨areaIndex (1,2,3),true,(162273/500000)⟩, ⟨areaIndex (0,5,7),false,(10378/15625)⟩, ⟨areaIndex (0,3,9),true,(158921/500000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 49,[24, 50, 503],⟨areaIndex (4,5,9),true,(2837/8000)⟩⟩, .support 80 ⟨areaIndex (4,6,7), areaIndex (1,4,7), areaIndex (1,4,6), (1023/1000)⟩ [28, 55] ⟨areaIndex (1,4,6),true,(140979/1000000)⟩,
   .support 81 ⟨areaIndex (2,6,9), areaIndex (2,8,9), areaIndex (2,6,8), (1023/1000)⟩ [5, 412] ⟨areaIndex (2,6,8),true,(190021/1000000)⟩, .regular ⟨.polynomial 51,[41],⟨areaIndex (3,4,5),false,(10991/40000)⟩⟩,
   .regular ⟨.polynomial 52,[10],⟨areaIndex (2,4,5),false,(329687/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,3,9, true⟩,[47, 511, 53, 559, 16, 7, 22],⟨areaIndex (3,6,9),true,(55089/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[502, 22, 41, 560, 573, 38, 552],⟨areaIndex (1,2,6),true,(136801/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[503, 27, 557, 44, 571, 495],⟨areaIndex (1,5,7),false,(703863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[503, 510, 558, 57, 573, 6, 498],⟨areaIndex (1,4,7),false,(562727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[504, 511, 559, 58, 45, 515, 512],⟨areaIndex (5,7,8),true,(125419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[503, 536, 548, 3, 549, 14, 9],⟨areaIndex (4,6,9),true,(97327/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,5, false⟩,[2, 520, 23, 551, 553, 12],⟨areaIndex (4,5,8),true,(24189/200000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(24189/200000)⟩, ⟨areaIndex (4,6,9),true,(97327/250000)⟩, ⟨areaIndex (5,7,8),true,(125419/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(562727/1000000)⟩, ⟨areaIndex (1,5,7),false,(703863/1000000)⟩, ⟨areaIndex (1,2,6),true,(136801/500000)⟩,
   ⟨areaIndex (3,6,9),true,(55089/250000)⟩, ⟨areaIndex (2,4,5),false,(329687/500000)⟩, ⟨areaIndex (3,4,5),false,(10991/40000)⟩,
   ⟨areaIndex (2,6,8),true,(190021/1000000)⟩, ⟨areaIndex (1,4,6),true,(140979/1000000)⟩, ⟨areaIndex (4,5,9),true,(2837/8000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[3, 521, 24, 552, 551, 33],⟨areaIndex (4,8,9),true,(35171/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[503, 34, 549, 21, 576, 570, 48],⟨areaIndex (0,6,7),true,(252679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[504, 1, 21, 554, 577, 571, 49],⟨areaIndex (0,6,8),true,(65277/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[7, 58, 34, 553, 557, 16],⟨areaIndex (4,5,6),true,(106163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[502, 29, 545, 549, 25, 49],⟨areaIndex (1,2,7),true,(27733/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[503, 30, 546, 550, 22, 47],⟨areaIndex (2,6,7),true,(142393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[504, 31, 547, 551, 13, 14],⟨areaIndex (4,5,7),false,(477593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[505, 32, 548, 552, 545, 42, 3],⟨areaIndex (5,6,7),true,(109983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[1, 10, 529, 8, 518, 30],⟨areaIndex (0,5,8),false,(130499/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 11, 530, 9, 54, 53, 4],⟨areaIndex (1,2,8),true,(72019/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[22, 525, 9, 10, 49, 2, 524],⟨areaIndex (6,7,8),true,(127363/1000000)⟩⟩, .regular ⟨.polynomial 53,[3, 525],⟨areaIndex (0,5,9),true,(709833/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(709833/1000000)⟩, ⟨areaIndex (6,7,8),true,(127363/1000000)⟩, ⟨areaIndex (1,2,8),true,(72019/250000)⟩,
   ⟨areaIndex (0,5,8),false,(130499/250000)⟩, ⟨areaIndex (5,6,7),true,(109983/1000000)⟩, ⟨areaIndex (4,5,7),false,(477593/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(142393/1000000)⟩, ⟨areaIndex (1,2,7),true,(27733/200000)⟩, ⟨areaIndex (4,5,6),true,(106163/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(65277/500000)⟩, ⟨areaIndex (0,6,7),true,(252679/1000000)⟩, ⟨areaIndex (4,8,9),true,(35171/250000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 55,[547, 14],⟨areaIndex (2,3,5),true,(725269/1000000)⟩⟩, .regular ⟨.polynomial 56,[579, 11, 5],⟨areaIndex (0,5,7),true,(227831/500000)⟩⟩,
   .regular ⟨.polynomial 57,[580, 11, 532],⟨areaIndex (0,5,8),true,(158277/500000)⟩⟩, .regular ⟨.polynomial 58,[13, 577, 529],⟨areaIndex (0,6,9),true,(438679/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[11, 571, 561],⟨areaIndex (1,2,3),true,(64933/200000)⟩⟩, .regular ⟨.polynomial 1,[7, 569, 557],⟨areaIndex (1,2,4),true,(118519/250000)⟩⟩,
   .regular ⟨.polynomial 2,[23, 568, 556],⟨areaIndex (1,2,5),true,(229801/500000)⟩⟩, .regular ⟨.polynomial 83,[564, 13, 45],⟨areaIndex (2,3,6),true,(8843/20000)⟩⟩,
   .regular ⟨.polynomial 60,[560, 29, 543],⟨areaIndex (2,4,6),true,(376021/1000000)⟩⟩, .regular ⟨.polynomial 63,[550, 51, 23],⟨areaIndex (3,5,7),true,(344833/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[22, 543, 24],⟨areaIndex (4,5,7),true,(84841/250000)⟩⟩, .regular ⟨.polynomial 66,[546, 544, 12],⟨areaIndex (4,6,7),true,(313363/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(313363/1000000)⟩, ⟨areaIndex (4,5,7),true,(84841/250000)⟩, ⟨areaIndex (3,5,7),true,(344833/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(376021/1000000)⟩, ⟨areaIndex (2,3,6),true,(8843/20000)⟩, ⟨areaIndex (1,2,5),true,(229801/500000)⟩,
   ⟨areaIndex (1,2,4),true,(118519/250000)⟩, ⟨areaIndex (1,2,3),true,(64933/200000)⟩, ⟨areaIndex (0,6,9),true,(438679/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(158277/500000)⟩, ⟨areaIndex (0,5,7),true,(227831/500000)⟩, ⟨areaIndex (2,3,5),true,(725269/1000000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 84,[7, 565, 6, 569, 522],⟨areaIndex (1,2,7),true,(3477/25000)⟩⟩, .regular ⟨.polynomial 85,[5, 566, 570, 4, 523],⟨areaIndex (2,6,7),true,(142463/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[580, 547, 578, 3, 29],⟨areaIndex (4,5,8),true,(120953/1000000)⟩⟩, .regular ⟨.polynomial 9,[583, 565, 577, 14, 532],⟨areaIndex (3,5,6),true,(177379/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[582, 20, 578, 5, 32],⟨areaIndex (4,5,6),true,(10617/100000)⟩⟩, .regular ⟨.polynomial 14,[596, 543, 591, 30, 536],⟨areaIndex (4,7,9),true,(39317/250000)⟩⟩,
   .regular ⟨.polynomial 15,[18, 544, 592, 58, 537],⟨areaIndex (5,7,9),true,(61473/500000)⟩⟩, .regular ⟨.polynomial 73,[600, 579, 32, 445, 15, 51, 540],⟨areaIndex (1,6,7),true,(25831/100000)⟩⟩,
   .regular ⟨.polynomial 75,[10, 572, 34, 50, 561, 573, 39],⟨areaIndex (3,7,8),true,(126543/1000000)⟩⟩, .regular ⟨.polynomial 21,[562, 49, 548, 51, 47, 573, 40],⟨areaIndex (3,8,9),true,(71411/500000)⟩⟩,
   .regular ⟨.polynomial 24,[50, 584, 585, 572, 592, 5, 540],⟨areaIndex (5,6,9),true,(27411/200000)⟩⟩, .regular ⟨.polynomial 25,[613, 4, 590, 23, 449, 49, 535],⟨areaIndex (0,3,7),true,(32967/250000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(32967/250000)⟩, ⟨areaIndex (5,6,9),true,(27411/200000)⟩, ⟨areaIndex (3,8,9),true,(71411/500000)⟩,
   ⟨areaIndex (3,7,8),true,(126543/1000000)⟩, ⟨areaIndex (1,6,7),true,(25831/100000)⟩, ⟨areaIndex (5,7,9),true,(61473/500000)⟩,
   ⟨areaIndex (4,7,9),true,(39317/250000)⟩, ⟨areaIndex (4,5,6),true,(10617/100000)⟩, ⟨areaIndex (3,5,6),true,(177379/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(120953/1000000)⟩, ⟨areaIndex (2,6,7),true,(142463/1000000)⟩, ⟨areaIndex (1,2,7),true,(3477/25000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 30,[607, 550, 50, 34, 59, 28, 544],⟨areaIndex (3,6,7),true,(8297/40000)⟩⟩, .regular ⟨.polynomial 76,[55, 551, 578, 43, 582, 38, 531],⟨areaIndex (3,4,7),true,(19339/125000)⟩⟩,
   .regular ⟨.polynomial 77,[20, 40, 592, 573, 19, 559, 45],⟨areaIndex (1,7,8),true,(52589/250000)⟩⟩, .regular ⟨.polynomial 31,[3, 601, 565],⟨areaIndex (0,3,9),true,(79467/250000)⟩⟩,
   .regular ⟨.polynomial 34,[548, 602, 9],⟨areaIndex (0,5,7),false,(664191/1000000)⟩⟩, .regular ⟨.polynomial 86,[16, 596, 586],⟨areaIndex (1,2,3),true,(8127/25000)⟩⟩,
   .regular ⟨.polynomial 39,[594, 3, 563],⟨areaIndex (1,4,7),true,(99089/250000)⟩⟩, .regular ⟨.polynomial 41,[4, 591, 556],⟨areaIndex (1,8,9),true,(99089/250000)⟩⟩,
   .regular ⟨.polynomial 42,[589, 585, 6],⟨areaIndex (2,3,4),true,(42589/125000)⟩⟩, .regular ⟨.polynomial 79,[590, 19, 8],⟨areaIndex (2,3,6),true,(55361/125000)⟩⟩,
   .regular ⟨.polynomial 44,[587, 580, 16],⟨areaIndex (2,4,9),true,(85817/250000)⟩⟩, .regular ⟨.polynomial 46,[21, 581, 561],⟨areaIndex (2,6,9),true,(328463/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(328463/1000000)⟩, ⟨areaIndex (2,4,9),true,(85817/250000)⟩, ⟨areaIndex (2,3,6),true,(55361/125000)⟩,
   ⟨areaIndex (2,3,4),true,(42589/125000)⟩, ⟨areaIndex (1,8,9),true,(99089/250000)⟩, ⟨areaIndex (1,4,7),true,(99089/250000)⟩,
   ⟨areaIndex (1,2,3),true,(8127/25000)⟩, ⟨areaIndex (0,5,7),false,(664191/1000000)⟩, ⟨areaIndex (0,3,9),true,(79467/250000)⟩,
   ⟨areaIndex (1,7,8),true,(52589/250000)⟩, ⟨areaIndex (3,4,7),true,(19339/125000)⟩, ⟨areaIndex (3,6,7),true,(8297/40000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 47,[577, 14, 563],⟨areaIndex (3,5,9),true,(164411/500000)⟩⟩, .regular ⟨.polynomial 48,[22, 570, 51],⟨areaIndex (4,5,7),true,(84843/250000)⟩⟩,
   .regular ⟨.polynomial 87,[43, 460, 19],⟨areaIndex (4,5,9),false,(10402/15625)⟩⟩, .regular ⟨.polynomial 49,[24, 50, 566],⟨areaIndex (4,5,9),true,(354637/1000000)⟩⟩,
   .support 80 ⟨areaIndex (4,6,7), areaIndex (1,4,7), areaIndex (1,4,6), (1023/1000)⟩ [28, 55] ⟨areaIndex (1,4,6),true,(140989/1000000)⟩, .support 81 ⟨areaIndex (2,6,9), areaIndex (2,8,9), areaIndex (2,6,8), (1023/1000)⟩ [5, 475] ⟨areaIndex (2,6,8),true,(190173/1000000)⟩,
   .regular ⟨.polynomial 51,[41],⟨areaIndex (3,4,5),false,(274731/1000000)⟩⟩, .regular ⟨.polynomial 52,[10],⟨areaIndex (2,4,5),false,(82411/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,3,9, true⟩,[47, 574, 53, 622, 16, 7, 22],⟨areaIndex (3,6,9),true,(13783/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[565, 22, 41, 623, 636, 38, 615],⟨areaIndex (1,2,6),true,(137861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[566, 27, 620, 44, 634, 558],⟨areaIndex (1,5,7),false,(351931/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[566, 573, 621, 57, 636, 6, 561],⟨areaIndex (1,4,7),false,(22509/40000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(22509/40000)⟩, ⟨areaIndex (1,5,7),false,(351931/500000)⟩, ⟨areaIndex (1,2,6),true,(137861/500000)⟩,
   ⟨areaIndex (3,6,9),true,(13783/62500)⟩, ⟨areaIndex (2,4,5),false,(82411/125000)⟩, ⟨areaIndex (3,4,5),false,(274731/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(190173/1000000)⟩, ⟨areaIndex (1,4,6),true,(140989/1000000)⟩, ⟨areaIndex (4,5,9),true,(354637/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(10402/15625)⟩, ⟨areaIndex (4,5,7),true,(84843/250000)⟩, ⟨areaIndex (3,5,9),true,(164411/500000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[567, 574, 622, 58, 45, 578, 575],⟨areaIndex (5,7,8),true,(62727/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[566, 599, 611, 3, 612, 14, 9],⟨areaIndex (4,6,9),true,(97337/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,5, false⟩,[2, 583, 23, 614, 616, 12],⟨areaIndex (4,5,8),true,(60477/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[3, 584, 24, 615, 614, 33],⟨areaIndex (4,8,9),true,(70343/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[566, 34, 612, 21, 639, 633, 48],⟨areaIndex (0,6,7),true,(253799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[567, 1, 21, 617, 640, 634, 49],⟨areaIndex (0,6,8),true,(130729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[7, 58, 34, 616, 620, 16],⟨areaIndex (4,5,6),true,(106171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[565, 29, 608, 612, 25, 49],⟨areaIndex (1,2,7),true,(8697/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[566, 30, 609, 613, 22, 47],⟨areaIndex (2,6,7),true,(2228/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[567, 31, 610, 614, 13, 14],⟨areaIndex (4,5,7),false,(477529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[568, 32, 611, 615, 608, 42, 3],⟨areaIndex (5,6,7),true,(21997/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[1, 10, 592, 8, 581, 30],⟨areaIndex (0,5,8),false,(521973/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(521973/1000000)⟩, ⟨areaIndex (5,6,7),true,(21997/200000)⟩, ⟨areaIndex (4,5,7),false,(477529/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(2228/15625)⟩, ⟨areaIndex (1,2,7),true,(8697/62500)⟩, ⟨areaIndex (4,5,6),true,(106171/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(130729/1000000)⟩, ⟨areaIndex (0,6,7),true,(253799/1000000)⟩, ⟨areaIndex (4,8,9),true,(70343/500000)⟩,
   ⟨areaIndex (4,5,8),true,(60477/500000)⟩, ⟨areaIndex (4,6,9),true,(97337/250000)⟩, ⟨areaIndex (5,7,8),true,(62727/500000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 11, 593, 9, 54, 53, 4],⟨areaIndex (1,2,8),true,(289549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[22, 588, 9, 10, 49, 2, 587],⟨areaIndex (6,7,8),true,(127373/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[3, 588],⟨areaIndex (0,5,9),true,(141967/200000)⟩⟩, .regular ⟨.polynomial 55,[610, 14],⟨areaIndex (2,3,5),true,(90663/125000)⟩⟩,
   .regular ⟨.polynomial 57,[642, 10, 594],⟨areaIndex (0,5,8),true,(316729/1000000)⟩⟩, .regular ⟨.polynomial 58,[12, 639, 591],⟨areaIndex (0,6,9),true,(439799/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[10, 633, 623],⟨areaIndex (1,2,3),true,(10161/31250)⟩⟩, .regular ⟨.polynomial 1,[6, 631, 619],⟨areaIndex (1,2,4),true,(475549/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[22, 630, 618],⟨areaIndex (1,2,5),true,(230861/500000)⟩⟩, .regular ⟨.polynomial 83,[626, 12, 44],⟨areaIndex (2,3,6),true,(443017/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[622, 28, 605],⟨areaIndex (2,4,6),true,(376173/1000000)⟩⟩, .regular ⟨.polynomial 63,[612, 50, 22],⟨areaIndex (3,5,7),true,(344997/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(344997/1000000)⟩, ⟨areaIndex (2,4,6),true,(376173/1000000)⟩, ⟨areaIndex (2,3,6),true,(443017/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(230861/500000)⟩, ⟨areaIndex (1,2,4),true,(475549/1000000)⟩, ⟨areaIndex (1,2,3),true,(10161/31250)⟩,
   ⟨areaIndex (0,6,9),true,(439799/1000000)⟩, ⟨areaIndex (0,5,8),true,(316729/1000000)⟩, ⟨areaIndex (2,3,5),true,(90663/125000)⟩,
   ⟨areaIndex (0,5,9),true,(141967/200000)⟩, ⟨areaIndex (6,7,8),true,(127373/1000000)⟩, ⟨areaIndex (1,2,8),true,(289549/1000000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 65,[21, 605, 23],⟨areaIndex (4,5,7),true,(21213/62500)⟩⟩, .regular ⟨.polynomial 66,[608, 606, 11],⟨areaIndex (4,6,7),true,(313373/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[7, 627, 6, 631, 584],⟨areaIndex (1,2,7),true,(139421/1000000)⟩⟩, .regular ⟨.polynomial 85,[5, 628, 632, 4, 585],⟨areaIndex (2,6,7),true,(142641/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[642, 609, 640, 3, 28],⟨areaIndex (4,5,8),true,(378/3125)⟩⟩, .regular ⟨.polynomial 9,[645, 627, 639, 13, 594],⟨areaIndex (3,5,6),true,(22173/125000)⟩⟩,
   .regular ⟨.polynomial 69,[644, 19, 640, 5, 31],⟨areaIndex (4,5,6),true,(106177/1000000)⟩⟩, .regular ⟨.polynomial 14,[658, 605, 653, 29, 598],⟨areaIndex (4,7,9),true,(78637/500000)⟩⟩,
   .regular ⟨.polynomial 73,[661, 640, 30, 506, 14, 49, 601],⟨areaIndex (1,6,7),true,(259283/1000000)⟩⟩, .regular ⟨.polynomial 75,[9, 633, 32, 48, 622, 634, 37],⟨areaIndex (3,7,8),true,(126617/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[623, 47, 609, 49, 45, 634, 38],⟨areaIndex (3,8,9),true,(142867/1000000)⟩⟩, .regular ⟨.polynomial 24,[48, 645, 646, 633, 653, 4, 601],⟨areaIndex (5,6,9),true,(137057/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(137057/1000000)⟩, ⟨areaIndex (3,8,9),true,(142867/1000000)⟩, ⟨areaIndex (3,7,8),true,(126617/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(259283/1000000)⟩, ⟨areaIndex (4,7,9),true,(78637/500000)⟩, ⟨areaIndex (4,5,6),true,(106177/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(22173/125000)⟩, ⟨areaIndex (4,5,8),true,(378/3125)⟩, ⟨areaIndex (2,6,7),true,(142641/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(139421/1000000)⟩, ⟨areaIndex (4,6,7),true,(313373/1000000)⟩, ⟨areaIndex (4,5,7),true,(21213/62500)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 25,[674, 65, 651, 21, 510, 47, 596],⟨areaIndex (0,3,7),true,(131879/1000000)⟩⟩, .regular ⟨.polynomial 30,[668, 611, 48, 32, 57, 26, 605],⟨areaIndex (3,6,7),true,(207873/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[53, 612, 639, 41, 643, 36, 592],⟨areaIndex (3,4,7),true,(154761/1000000)⟩⟩, .regular ⟨.polynomial 77,[19, 38, 653, 634, 18, 620, 43],⟨areaIndex (1,7,8),true,(52747/250000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 662, 626],⟨areaIndex (0,3,9),true,(317879/1000000)⟩⟩, .regular ⟨.polynomial 86,[14, 656, 646],⟨areaIndex (1,2,3),true,(325421/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[654, 2, 623],⟨areaIndex (1,4,7),true,(99247/250000)⟩⟩, .regular ⟨.polynomial 41,[3, 651, 616],⟨areaIndex (1,8,9),true,(99247/250000)⟩⟩,
   .regular ⟨.polynomial 42,[649, 645, 5],⟨areaIndex (2,3,4),true,(340761/1000000)⟩⟩, .regular ⟨.polynomial 79,[650, 17, 7],⟨areaIndex (2,3,6),true,(221757/500000)⟩⟩,
   .regular ⟨.polynomial 44,[647, 640, 14],⟨areaIndex (2,4,9),true,(171637/500000)⟩⟩, .regular ⟨.polynomial 46,[19, 641, 621],⟨areaIndex (2,6,9),true,(328641/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(328641/1000000)⟩, ⟨areaIndex (2,4,9),true,(171637/500000)⟩, ⟨areaIndex (2,3,6),true,(221757/500000)⟩,
   ⟨areaIndex (2,3,4),true,(340761/1000000)⟩, ⟨areaIndex (1,8,9),true,(99247/250000)⟩, ⟨areaIndex (1,4,7),true,(99247/250000)⟩,
   ⟨areaIndex (1,2,3),true,(325421/1000000)⟩, ⟨areaIndex (0,3,9),true,(317879/1000000)⟩, ⟨areaIndex (1,7,8),true,(52747/250000)⟩,
   ⟨areaIndex (3,4,7),true,(154761/1000000)⟩, ⟨areaIndex (3,6,7),true,(207873/1000000)⟩, ⟨areaIndex (0,3,7),true,(131879/1000000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 47,[637, 13, 623],⟨areaIndex (3,5,9),true,(328867/1000000)⟩⟩, .regular ⟨.polynomial 48,[20, 630, 48],⟨areaIndex (4,5,7),true,(169707/500000)⟩⟩,
   .regular ⟨.polynomial 49,[21, 46, 625],⟨areaIndex (4,5,9),true,(177323/500000)⟩⟩, .support 80 ⟨areaIndex (4,6,7), areaIndex (1,4,7), areaIndex (1,4,6), (1023/1000)⟩ [25, 51] ⟨areaIndex (1,4,6),true,(70497/500000)⟩,
   .support 81 ⟨areaIndex (2,6,9), areaIndex (2,8,9), areaIndex (2,6,8), (1023/1000)⟩ [4, 534] ⟨areaIndex (2,6,8),true,(47569/250000)⟩, .regular ⟨.polynomial 51,[37],⟨areaIndex (3,4,5),false,(34337/125000)⟩⟩,
   .regular ⟨.polynomial 52,[9],⟨areaIndex (2,4,5),false,(659239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,3,9, true⟩,[43, 633, 49, 681, 14, 6, 20],⟨areaIndex (3,6,9),true,(27579/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[624, 20, 38, 682, 695, 35, 674],⟨areaIndex (1,2,6),true,(4332/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[624, 631, 679, 52, 694, 5, 619],⟨areaIndex (1,4,7),false,(140681/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[625, 632, 680, 53, 41, 636, 633],⟨areaIndex (5,7,8),true,(125479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,9, true⟩,[626, 633, 681, 54, 44, 23],⟨areaIndex (5,7,9),true,(122947/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(122947/1000000)⟩, ⟨areaIndex (5,7,8),true,(125479/1000000)⟩, ⟨areaIndex (1,4,7),false,(140681/250000)⟩,
   ⟨areaIndex (1,2,6),true,(4332/15625)⟩, ⟨areaIndex (3,6,9),true,(27579/125000)⟩, ⟨areaIndex (2,4,5),false,(659239/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(34337/125000)⟩, ⟨areaIndex (2,6,8),true,(47569/250000)⟩, ⟨areaIndex (1,4,6),true,(70497/500000)⟩,
   ⟨areaIndex (4,5,9),true,(177323/500000)⟩, ⟨areaIndex (4,5,7),true,(169707/500000)⟩, ⟨areaIndex (3,5,9),true,(328867/1000000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[625, 658, 670, 3, 671, 13, 9],⟨areaIndex (4,6,9),true,(6084/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,5, false⟩,[3, 642, 21, 673, 675, 11],⟨areaIndex (4,5,8),true,(120961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[4, 643, 22, 674, 673, 30],⟨areaIndex (4,8,9),true,(140687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[625, 31, 671, 20, 698, 692, 45],⟨areaIndex (0,6,7),true,(127289/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[626, 1, 20, 676, 699, 693, 46],⟨areaIndex (0,6,8),true,(130851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[66, 54, 32, 675, 679, 15],⟨areaIndex (4,5,6),true,(53089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[624, 27, 667, 671, 24, 46],⟨areaIndex (1,2,7),true,(34867/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[625, 28, 668, 672, 21, 44],⟨areaIndex (2,6,7),true,(142727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[626, 29, 669, 673, 13, 14],⟨areaIndex (4,5,7),false,(477491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[627, 30, 670, 674, 667, 39, 3],⟨areaIndex (5,6,7),true,(109987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 11, 651, 8, 50, 49, 3],⟨areaIndex (1,2,8),true,(5811/20000)⟩⟩, .regular ⟨.polynomial 53,[1, 645],⟨areaIndex (0,5,9),true,(709837/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(709837/1000000)⟩, ⟨areaIndex (1,2,8),true,(5811/20000)⟩, ⟨areaIndex (5,6,7),true,(109987/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(477491/1000000)⟩, ⟨areaIndex (2,6,7),true,(142727/1000000)⟩, ⟨areaIndex (1,2,7),true,(34867/250000)⟩,
   ⟨areaIndex (4,5,6),true,(53089/500000)⟩, ⟨areaIndex (0,6,8),true,(130851/1000000)⟩, ⟨areaIndex (0,6,7),true,(127289/500000)⟩,
   ⟨areaIndex (4,8,9),true,(140687/1000000)⟩, ⟨areaIndex (4,5,8),true,(120961/1000000)⟩, ⟨areaIndex (4,6,9),true,(6084/15625)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 56,[698, 8, 2],⟨areaIndex (0,5,7),true,(91513/200000)⟩⟩, .regular ⟨.polynomial 57,[699, 8, 651],⟨areaIndex (0,5,8),true,(316851/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[10, 696, 648],⟨areaIndex (0,6,9),true,(220289/500000)⟩⟩, .regular ⟨.polynomial 1,[4, 687, 675],⟨areaIndex (1,2,4),true,(9531/20000)⟩⟩,
   .regular ⟨.polynomial 2,[19, 686, 674],⟨areaIndex (1,2,5),true,(28953/62500)⟩⟩, .regular ⟨.polynomial 83,[682, 9, 39],⟨areaIndex (2,3,6),true,(1109/2500)⟩⟩,
   .regular ⟨.polynomial 60,[678, 25, 661],⟨areaIndex (2,4,6),true,(94069/250000)⟩⟩, .regular ⟨.polynomial 63,[668, 45, 20],⟨areaIndex (3,5,7),true,(43137/125000)⟩⟩,
   .regular ⟨.polynomial 65,[18, 661, 21],⟨areaIndex (4,5,7),true,(4243/12500)⟩⟩, .regular ⟨.polynomial 85,[3, 682, 686, 2, 639],⟨areaIndex (2,6,7),true,(3569/25000)⟩⟩,
   .regular ⟨.polynomial 68,[696, 663, 694, 1, 24],⟨areaIndex (4,5,8),true,(60483/500000)⟩⟩, .regular ⟨.polynomial 69,[697, 13, 693, 2, 84],⟨areaIndex (4,5,6),true,(53091/500000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(53091/500000)⟩, ⟨areaIndex (4,5,8),true,(60483/500000)⟩, ⟨areaIndex (2,6,7),true,(3569/25000)⟩,
   ⟨areaIndex (4,5,7),true,(4243/12500)⟩, ⟨areaIndex (3,5,7),true,(43137/125000)⟩, ⟨areaIndex (2,4,6),true,(94069/250000)⟩,
   ⟨areaIndex (2,3,6),true,(1109/2500)⟩, ⟨areaIndex (1,2,5),true,(28953/62500)⟩, ⟨areaIndex (1,2,4),true,(9531/20000)⟩,
   ⟨areaIndex (0,6,9),true,(220289/500000)⟩, ⟨areaIndex (0,5,8),true,(316851/1000000)⟩, ⟨areaIndex (0,5,7),true,(91513/200000)⟩] ++ state51

theorem steps52_checked : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 14,[711, 658, 706, 23, 651],⟨areaIndex (4,7,9),true,(78639/500000)⟩⟩, .regular ⟨.polynomial 74,[12, 685, 26, 717, 11, 686, 30],⟨areaIndex (0,7,8),true,(8301/40000)⟩⟩,
   .regular ⟨.polynomial 75,[6, 686, 27, 41, 675, 687, 31],⟨areaIndex (3,7,8),true,(126663/1000000)⟩⟩, .regular ⟨.polynomial 24,[40, 697, 698, 685, 705, 3, 653],⟨areaIndex (5,6,9),true,(68529/500000)⟩⟩,
   .regular ⟨.polynomial 76,[43, 662, 689, 32, 693, 27, 642],⟨areaIndex (3,4,7),true,(15479/100000)⟩⟩, .regular ⟨.polynomial 77,[13, 30, 703, 684, 12, 670, 34],⟨areaIndex (1,7,8),true,(52857/250000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 712, 663],⟨areaIndex (0,8,9),true,(15741/40000)⟩⟩, .regular ⟨.polynomial 42,[696, 692, 2],⟨areaIndex (2,3,4),true,(34079/100000)⟩⟩,
   .regular ⟨.polynomial 88,[697, 687, 5],⟨areaIndex (2,3,8),true,(312663/1000000)⟩⟩, .regular ⟨.polynomial 44,[694, 687, 8],⟨areaIndex (2,4,9),true,(171639/500000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 688, 668],⟨areaIndex (2,6,9),true,(8219/25000)⟩⟩, .regular ⟨.polynomial 89,[567, 648, 35],⟨areaIndex (3,5,9),false,(38933/50000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(38933/50000)⟩, ⟨areaIndex (2,6,9),true,(8219/25000)⟩, ⟨areaIndex (2,4,9),true,(171639/500000)⟩,
   ⟨areaIndex (2,3,8),true,(312663/1000000)⟩, ⟨areaIndex (2,3,4),true,(34079/100000)⟩, ⟨areaIndex (0,8,9),true,(15741/40000)⟩,
   ⟨areaIndex (1,7,8),true,(52857/250000)⟩, ⟨areaIndex (3,4,7),true,(15479/100000)⟩, ⟨areaIndex (5,6,9),true,(68529/500000)⟩,
   ⟨areaIndex (3,7,8),true,(126663/1000000)⟩, ⟨areaIndex (0,7,8),true,(8301/40000)⟩, ⟨areaIndex (4,7,9),true,(78639/500000)⟩] ++ state52

theorem steps53_checked : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 48,[13, 677, 37],⟨areaIndex (4,5,7),true,(67889/200000)⟩⟩, .regular ⟨.polynomial 52,[5],⟨areaIndex (2,4,5),false,(65921/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,3,5, true⟩,[666, 10, 23, 724, 669, 2],⟨areaIndex (3,5,6),false,(428837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,5, false⟩,[41, 680, 9, 711, 713, 2],⟨areaIndex (4,5,8),true,(120967/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(120967/1000000)⟩, ⟨areaIndex (3,5,6),false,(428837/1000000)⟩, ⟨areaIndex (2,4,5),false,(65921/100000)⟩,
   ⟨areaIndex (4,5,7),true,(67889/200000)⟩] ++ state53

theorem steps54_checked : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,5,9),true,(709837/1000000)⟩, ⟨areaIndex (0,6,9),true,(220289/500000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(15741/40000)⟩, ⟨areaIndex (1,2,4),true,(9531/20000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(312663/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(65921/100000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(171639/500000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(8219/25000)⟩,
   ⟨areaIndex (3,5,6),false,(428837/1000000)⟩, ⟨areaIndex (4,5,7),true,(67889/200000)⟩, ⟨areaIndex (4,5,8),true,(120967/1000000)⟩,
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
  have hb54 := replayFast_sound hs hx hr hb53 steps53_checked
  have hb55 := replayFast_sound hs hx hr hb54 steps54_checked
  have hsub : exported.all (state54.contains) = true := by decide +kernel
  intro e he
  exact hb55 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmhpStage1
