module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmppppmmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppmmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(136721/250000)), ((21139/200000),(479911/1000000)), ((11363/20000),(881577/1000000)), ((26211/50000),(907/1000)), ((11363/20000),(881577/1000000)), ((572979/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((297131/1000000),(708787/1000000)), ((212863/1000000),(622081/1000000)), ((211197/1000000),(663091/1000000)), ((95629/200000),(887363/1000000)), ((181939/250000),(1)), ((119863/1000000),(141761/250000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,7) true,
   Bracket.fact (1,2,7) true, Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true,
   Bracket.fact (3,4,7) true, Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false,
   Bracket.fact (2,5,7) false, Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true,
   Bracket.fact (1,2,8) true, Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true,
   Bracket.fact (3,4,8) true, Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false,
   Bracket.fact (2,5,8) false, Bracket.fact (2,3,8) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(3770080243/5000000000)⟩, ⟨areaIndex (2,5,8),false,(657090921657/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(18943241/20000000)⟩, ⟨areaIndex (1,5,9),false,(47711935779/50000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(6518768399/10000000000)⟩, ⟨areaIndex (1,2,8),false,(344244489583/500000000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,8,9),false,(307/400)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,8),false,(756090424033/1000000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(216088495733/250000000000)⟩, ⟨areaIndex (0,1,7),false,(16948485487/40000000000)⟩,
   ⟨areaIndex (0,1,4),false,(87446963593/125000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(33911504267/250000000000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(11363/20000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (3770080243/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (657090921657/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (18943241/20000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (47711935779/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (6518768399/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (344244489583/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (307/400) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (756090424033/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (216088495733/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (16948485487/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (87446963593/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (33911504267/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (11363/20000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 1 2 3 5 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 7 2 3 5 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 5 0 3 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 7 1 3 5 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 5 0 2 4 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 4 8 0 1 3 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 8 2 3 4 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,3,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,4,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,2,4,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,5,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (4,5,8,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def terms25 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms27 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms28 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (0,1,3) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,2,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,3,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,3,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (0,5,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,2,4) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,3,4) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,4,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,5,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (3,5,9) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (4,5,7) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 1 4 2 5 7 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 4 7 0 1 3 5

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 4 8 0 3 5 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,2,7,8)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,4,7,9)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (2,5,7,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (4,5,7,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def terms55 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation56 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (1,2,8) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨8,1,2,3,5⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (1,3,4,8)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (1,4,5,8)

def clause63 : Clause := [(relation63.index facts true).getD []]

def terms64 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   clause25_holds S hbox hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   clause64_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 45, 30],⟨areaIndex (1,5,8),false,(618171/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 37, 31],⟨areaIndex (2,3,8),false,(575163/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 38, 30],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 3,[69, 59, 67, 65, 24],⟨areaIndex (0,2,5),true,(56309/500000)⟩⟩,
   .regular ⟨.polynomial 4,[70, 43, 0, 56, 22],⟨areaIndex (1,2,5),true,(108853/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 45, 54, 46, 5],⟨areaIndex (1,2,3),true,(99023/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[48, 41, 46, 45, 9],⟨areaIndex (2,4,9),true,(4121/40000)⟩⟩, .regular ⟨.polynomial 7,[46, 41, 45, 44, 8],⟨areaIndex (2,4,7),true,(55693/500000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 38, 53, 49, 14],⟨areaIndex (2,3,8),true,(12803/62500)⟩⟩, .regular ⟨.polynomial 9,[4, 39, 56, 45, 12],⟨areaIndex (1,5,8),true,(43023/200000)⟩⟩,
   .regular ⟨.polynomial 10,[49, 40, 46, 43, 13],⟨areaIndex (4,5,8),true,(5971/62500)⟩⟩, .regular ⟨.polynomial 11,[71, 0, 66, 47, 8],⟨areaIndex (0,5,8),true,(4129/40000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(4129/40000)⟩, ⟨areaIndex (4,5,8),true,(5971/62500)⟩, ⟨areaIndex (1,5,8),true,(43023/200000)⟩,
   ⟨areaIndex (2,3,8),true,(12803/62500)⟩, ⟨areaIndex (2,4,7),true,(55693/500000)⟩, ⟨areaIndex (2,4,9),true,(4121/40000)⟩,
   ⟨areaIndex (1,2,3),true,(99023/1000000)⟩, ⟨areaIndex (1,2,5),true,(108853/1000000)⟩, ⟨areaIndex (0,2,5),true,(56309/500000)⟩,
   ⟨areaIndex (2,4,8),false,(509577/1000000)⟩, ⟨areaIndex (2,3,8),false,(575163/1000000)⟩, ⟨areaIndex (1,5,8),false,(618171/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[42, 78, 48, 77, 3, 76, 15],⟨areaIndex (0,1,8),true,(27857/250000)⟩⟩, .regular ⟨.polynomial 13,[54, 56, 43, 64, 49, 59, 11],⟨areaIndex (1,5,7),true,(34473/200000)⟩⟩,
   .regular ⟨.polynomial 14,[73, 50, 46, 10, 69, 55, 16],⟨areaIndex (0,3,8),true,(128021/1000000)⟩⟩, .regular ⟨.polynomial 15,[62, 49, 45, 66, 60, 52, 14],⟨areaIndex (2,3,7),true,(160373/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[78, 46, 71, 57, 76, 49, 31],⟨areaIndex (2,4,8),true,(81423/500000)⟩⟩, .regular ⟨.polynomial 17,[82, 6, 64, 72, 81, 49, 32],⟨areaIndex (1,4,8),true,(113443/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[60, 43, 51, 52, 59, 45, 20],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩, .regular ⟨.polynomial 19,[4, 7, 49],⟨areaIndex (0,3,5),true,(162123/500000)⟩⟩,
   .regular ⟨.polynomial 20,[75, 8, 9],⟨areaIndex (0,4,5),true,(291761/1000000)⟩⟩, .regular ⟨.polynomial 21,[72, 65, 13],⟨areaIndex (1,2,4),true,(148693/500000)⟩⟩,
   .regular ⟨.polynomial 22,[24, 5, 11],⟨areaIndex (2,5,8),false,(124639/200000)⟩⟩, .regular ⟨.polynomial 23,[53, 4, 48],⟨areaIndex (3,5,7),true,(56303/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(56303/200000)⟩, ⟨areaIndex (2,5,8),false,(124639/200000)⟩, ⟨areaIndex (1,2,4),true,(148693/500000)⟩,
   ⟨areaIndex (0,4,5),true,(291761/1000000)⟩, ⟨areaIndex (0,3,5),true,(162123/500000)⟩, ⟨areaIndex (3,7,8),true,(19103/200000)⟩,
   ⟨areaIndex (1,4,8),true,(113443/1000000)⟩, ⟨areaIndex (2,4,8),true,(81423/500000)⟩, ⟨areaIndex (2,3,7),true,(160373/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(128021/1000000)⟩, ⟨areaIndex (1,5,7),true,(34473/200000)⟩, ⟨areaIndex (0,1,8),true,(27857/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[13, 50, 47],⟨areaIndex (4,5,9),true,(4399/15625)⟩⟩, .regular ⟨.polynomial 25,[64],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .support 26 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [76, 3] ⟨areaIndex (1,2,5),true,(109037/1000000)⟩, .support 27 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [5, 34] ⟨areaIndex (1,2,3),true,(21577/200000)⟩,
   .regular ⟨.polynomial 28,[7],⟨areaIndex (0,2,5),true,(291761/1000000)⟩⟩, .regular ⟨.polynomial 29,[62],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[49, 14, 88, 91, 85, 13, 62],⟨areaIndex (4,7,8),true,(20103/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[47, 65, 85, 92, 90, 73, 63],⟨areaIndex (3,4,7),true,(25343/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[46, 21, 20, 87, 97, 80, 79],⟨areaIndex (1,3,8),true,(328741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[47, 22, 21, 88, 96, 77, 19],⟨areaIndex (1,7,8),true,(6407/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[48, 23, 22, 89, 92, 2, 10],⟨areaIndex (3,7,8),true,(116709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[49, 24, 23, 90, 92, 66, 64],⟨areaIndex (3,8,9),true,(27639/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(27639/200000)⟩, ⟨areaIndex (3,7,8),true,(116709/1000000)⟩, ⟨areaIndex (1,7,8),true,(6407/62500)⟩,
   ⟨areaIndex (1,3,8),true,(328741/1000000)⟩, ⟨areaIndex (3,4,7),true,(25343/250000)⟩, ⟨areaIndex (4,7,8),true,(20103/200000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(291761/1000000)⟩, ⟨areaIndex (1,2,3),true,(21577/200000)⟩,
   ⟨areaIndex (1,2,5),true,(109037/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (4,5,9),true,(4399/15625)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[48, 58, 89, 90, 102, 86, 85],⟨areaIndex (1,2,7),true,(57769/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[47, 29, 81, 0, 24, 97, 92],⟨areaIndex (0,7,8),true,(5897/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[46, 72, 4, 1, 86, 80, 70],⟨areaIndex (3,4,7),true,(121909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[46, 0, 83, 85, 103, 19, 18],⟨areaIndex (0,5,7),true,(77173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[46, 16, 26, 86, 89, 80, 75],⟨areaIndex (2,7,9),true,(110469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,2, true⟩,[47, 71, 31, 8, 107, 60, 58],⟨areaIndex (0,2,8),false,(46567/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[48, 72, 32, 9, 48],⟨areaIndex (1,5,8),false,(56843/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[49, 73, 33, 10, 15, 84],⟨areaIndex (2,3,8),true,(7517/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[50, 74, 34, 11, 17, 14],⟨areaIndex (2,5,8),false,(510443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[15, 21, 82, 29, 111, 110, 109],⟨areaIndex (0,1,7),true,(112071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[16, 76, 82, 2, 112, 111, 110],⟨areaIndex (0,1,8),true,(75107/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[17, 77, 83, 3, 18, 27],⟨areaIndex (0,5,8),true,(16207/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(16207/125000)⟩, ⟨areaIndex (0,1,8),true,(75107/500000)⟩, ⟨areaIndex (0,1,7),true,(112071/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(510443/1000000)⟩, ⟨areaIndex (2,3,8),true,(7517/31250)⟩, ⟨areaIndex (1,5,8),false,(56843/100000)⟩,
   ⟨areaIndex (0,2,8),false,(46567/62500)⟩, ⟨areaIndex (2,7,9),true,(110469/1000000)⟩, ⟨areaIndex (0,5,7),true,(77173/500000)⟩,
   ⟨areaIndex (3,4,7),true,(121909/1000000)⟩, ⟨areaIndex (0,7,8),true,(5897/50000)⟩, ⟨areaIndex (1,2,7),true,(57769/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[18, 78, 84, 4, 59, 57],⟨areaIndex (1,2,8),false,(671139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[19, 79, 85, 5, 22, 96],⟨areaIndex (1,5,8),true,(224659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[20, 80, 86, 6, 20],⟨areaIndex (2,3,8),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[21, 81, 87, 7, 90, 84],⟨areaIndex (4,5,8),true,(99767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[7, 77, 86, 89, 23, 112],⟨areaIndex (0,2,7),true,(103989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 78, 87, 90, 92, 36],⟨areaIndex (2,4,7),true,(9757/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 79, 88, 91, 94, 83, 18],⟨areaIndex (3,7,9),true,(67561/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[10, 80, 89, 92, 48, 30, 81],⟨areaIndex (4,7,9),true,(16147/125000)⟩⟩,
   .regular ⟨.polynomial 30,[22, 81],⟨areaIndex (1,3,5),true,(351181/500000)⟩⟩, .regular ⟨.polynomial 31,[91, 22],⟨areaIndex (2,3,5),true,(716559/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[92, 27],⟨areaIndex (2,4,5),true,(140073/200000)⟩⟩, .regular ⟨.polynomial 33,[13, 117, 105],⟨areaIndex (0,1,3),true,(298071/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(298071/1000000)⟩, ⟨areaIndex (2,4,5),true,(140073/200000)⟩, ⟨areaIndex (2,3,5),true,(716559/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(351181/500000)⟩, ⟨areaIndex (4,7,9),true,(16147/125000)⟩, ⟨areaIndex (3,7,9),true,(67561/500000)⟩,
   ⟨areaIndex (2,4,7),true,(9757/62500)⟩, ⟨areaIndex (0,2,7),true,(103989/1000000)⟩, ⟨areaIndex (4,5,8),true,(99767/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (1,5,8),true,(224659/1000000)⟩, ⟨areaIndex (1,2,8),false,(671139/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[7, 22, 94],⟨areaIndex (0,2,8),true,(314929/1000000)⟩⟩, .regular ⟨.polynomial 35,[46, 13, 91],⟨areaIndex (0,3,5),true,(350677/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[120, 115, 7],⟨areaIndex (0,3,9),true,(160561/500000)⟩⟩, .regular ⟨.polynomial 37,[23, 116, 87],⟨areaIndex (0,5,9),true,(170173/500000)⟩⟩,
   .regular ⟨.polynomial 38,[27, 108, 10],⟨areaIndex (1,2,4),true,(7293/20000)⟩⟩, .regular ⟨.polynomial 39,[111, 109, 26],⟨areaIndex (1,3,4),true,(307909/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[48, 16, 14],⟨areaIndex (1,4,5),true,(437869/1000000)⟩⟩, .regular ⟨.polynomial 41,[104, 26, 91],⟨areaIndex (2,5,9),true,(296469/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[98, 32, 91],⟨areaIndex (3,5,9),true,(64839/200000)⟩⟩, .regular ⟨.polynomial 43,[17, 38, 94],⟨areaIndex (4,5,7),true,(146641/500000)⟩⟩,
   .regular ⟨.polynomial 4,[136, 11, 41, 5, 88],⟨areaIndex (1,2,5),true,(38913/200000)⟩⟩, .regular ⟨.polynomial 44,[133, 108, 42, 17, 73],⟨areaIndex (0,2,7),true,(111601/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(111601/1000000)⟩, ⟨areaIndex (1,2,5),true,(38913/200000)⟩, ⟨areaIndex (4,5,7),true,(146641/500000)⟩,
   ⟨areaIndex (3,5,9),true,(64839/200000)⟩, ⟨areaIndex (2,5,9),true,(296469/1000000)⟩, ⟨areaIndex (1,4,5),true,(437869/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(307909/1000000)⟩, ⟨areaIndex (1,2,4),true,(7293/20000)⟩, ⟨areaIndex (0,5,9),true,(170173/500000)⟩,
   ⟨areaIndex (0,3,9),true,(160561/500000)⟩, ⟨areaIndex (0,3,5),true,(350677/1000000)⟩, ⟨areaIndex (0,2,8),true,(314929/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[7, 112, 121, 114, 46],⟨areaIndex (1,2,3),true,(2294/15625)⟩⟩, .regular ⟨.polynomial 6,[115, 5, 113, 14, 43],⟨areaIndex (2,4,9),true,(110521/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[15, 108, 57, 111, 29],⟨areaIndex (2,4,7),true,(19659/125000)⟩⟩, .regular ⟨.polynomial 46,[15, 108, 13, 9, 81],⟨areaIndex (0,3,4),true,(34261/250000)⟩⟩,
   .regular ⟨.polynomial 47,[47, 106, 14, 112, 46],⟨areaIndex (0,5,8),true,(68893/500000)⟩⟩, .regular ⟨.polynomial 9,[6, 107, 20, 113, 47],⟨areaIndex (1,5,8),true,(236001/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[19, 108, 114, 111, 48],⟨areaIndex (4,5,8),true,(5021/50000)⟩⟩, .regular ⟨.polynomial 48,[116, 61, 113, 12, 115, 123, 89],⟨areaIndex (5,7,8),true,(24881/250000)⟩⟩,
   .regular ⟨.polynomial 13,[22, 46, 110, 43, 116, 126, 29],⟨areaIndex (1,5,7),true,(205883/1000000)⟩⟩, .regular ⟨.polynomial 14,[5, 117, 113, 52, 136, 23, 83],⟨areaIndex (0,3,8),true,(149741/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[25, 116, 112, 45, 49, 119, 39],⟨areaIndex (2,3,7),true,(469/2500)⟩⟩, .regular ⟨.polynomial 16,[145, 113, 138, 25, 22, 116, 98],⟨areaIndex (2,4,8),true,(84513/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(84513/500000)⟩, ⟨areaIndex (2,3,7),true,(469/2500)⟩, ⟨areaIndex (0,3,8),true,(149741/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(205883/1000000)⟩, ⟨areaIndex (5,7,8),true,(24881/250000)⟩, ⟨areaIndex (4,5,8),true,(5021/50000)⟩,
   ⟨areaIndex (1,5,8),true,(236001/1000000)⟩, ⟨areaIndex (0,5,8),true,(68893/500000)⟩, ⟨areaIndex (0,3,4),true,(34261/250000)⟩,
   ⟨areaIndex (2,4,7),true,(19659/125000)⟩, ⟨areaIndex (2,4,9),true,(110521/1000000)⟩, ⟨areaIndex (1,2,3),true,(2294/15625)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 49,[24, 14, 22, 128, 148, 45, 90],⟨areaIndex (0,4,7),true,(132673/1000000)⟩⟩, .regular ⟨.polynomial 17,[25, 6, 28, 140, 149, 117, 100],⟨areaIndex (1,4,8),true,(2361/20000)⟩⟩,
   .regular ⟨.polynomial 50,[17, 141, 22, 118, 23, 7, 101],⟨areaIndex (4,8,9),true,(106857/1000000)⟩⟩, .regular ⟨.polynomial 51,[15, 49, 121],⟨areaIndex (0,2,8),true,(322541/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 11, 118],⟨areaIndex (0,3,5),true,(380527/1000000)⟩⟩, .regular ⟨.polynomial 20,[144, 12, 10],⟨areaIndex (0,4,5),true,(165603/500000)⟩⟩,
   .regular ⟨.polynomial 52,[5, 143, 34],⟨areaIndex (0,4,9),true,(354849/1000000)⟩⟩, .regular ⟨.polynomial 21,[54, 135, 16],⟨areaIndex (1,2,4),true,(36581/100000)⟩⟩,
   .regular ⟨.polynomial 53,[129, 126, 12],⟨areaIndex (2,5,8),true,(71381/250000)⟩⟩, .regular ⟨.polynomial 23,[123, 58, 13],⟨areaIndex (3,5,7),true,(309233/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[15, 63, 14],⟨areaIndex (4,5,7),true,(300459/1000000)⟩⟩, .regular ⟨.polynomial 25,[36],⟨areaIndex (2,4,9),false,(59927/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(59927/200000)⟩, ⟨areaIndex (4,5,7),true,(300459/1000000)⟩, ⟨areaIndex (3,5,7),true,(309233/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(71381/250000)⟩, ⟨areaIndex (1,2,4),true,(36581/100000)⟩, ⟨areaIndex (0,4,9),true,(354849/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(165603/500000)⟩, ⟨areaIndex (0,3,5),true,(380527/1000000)⟩, ⟨areaIndex (0,2,8),true,(322541/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(106857/1000000)⟩, ⟨areaIndex (1,4,8),true,(2361/20000)⟩, ⟨areaIndex (0,4,7),true,(132673/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 28,[6],⟨areaIndex (0,2,5),true,(165603/500000)⟩⟩, .regular ⟨.polynomial 29,[39],⟨areaIndex (3,4,5),false,(283441/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[39],⟨areaIndex (2,3,4),false,(59927/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[118, 16, 157, 27, 154, 15, 131],⟨areaIndex (4,7,8),true,(5059/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[58, 134, 62, 28, 9, 26, 13],⟨areaIndex (4,7,9),true,(138391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[115, 22, 24, 156, 41, 35, 44],⟨areaIndex (1,3,8),true,(87069/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[116, 23, 25, 157, 56, 146, 21],⟨areaIndex (1,7,8),true,(54499/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[117, 24, 26, 158, 161, 64, 9],⟨areaIndex (3,7,8),true,(124051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[118, 25, 27, 159, 41, 135, 35],⟨areaIndex (3,8,9),true,(30047/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[118, 4, 158, 20, 171, 13, 154],⟨areaIndex (1,2,7),true,(60913/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[116, 31, 150, 0, 59, 18, 161],⟨areaIndex (0,7,8),true,(13211/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[58, 141, 4, 1, 41, 149, 139],⟨areaIndex (3,4,7),true,(31727/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(31727/250000)⟩, ⟨areaIndex (0,7,8),true,(13211/100000)⟩, ⟨areaIndex (1,2,7),true,(60913/500000)⟩,
   ⟨areaIndex (3,8,9),true,(30047/200000)⟩, ⟨areaIndex (3,7,8),true,(124051/1000000)⟩, ⟨areaIndex (1,7,8),true,(54499/500000)⟩,
   ⟨areaIndex (1,3,8),true,(87069/250000)⟩, ⟨areaIndex (4,7,9),true,(138391/1000000)⟩, ⟨areaIndex (4,7,8),true,(5059/50000)⟩,
   ⟨areaIndex (2,3,4),false,(59927/200000)⟩, ⟨areaIndex (3,4,5),false,(283441/1000000)⟩, ⟨areaIndex (0,2,5),true,(165603/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[114, 14, 27, 154, 157, 148, 40],⟨areaIndex (2,7,9),true,(11211/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[115, 139, 31, 7, 115],⟨areaIndex (1,5,8),false,(109779/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[116, 140, 32, 8, 37, 52],⟨areaIndex (2,3,8),true,(265827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[117, 141, 33, 9, 40, 81],⟨areaIndex (2,5,8),false,(121129/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[82, 18, 149, 29, 178, 52, 176],⟨areaIndex (0,1,7),true,(114027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[83, 143, 20, 2, 179, 53, 177],⟨areaIndex (0,1,8),true,(39389/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[84, 144, 21, 3, 17, 25],⟨areaIndex (0,5,8),true,(123/800)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[85, 145, 22, 4, 126, 124],⟨areaIndex (1,2,8),false,(13411/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[86, 146, 23, 5, 45, 59],⟨areaIndex (1,5,8),true,(241053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[87, 147, 24, 6, 87],⟨areaIndex (2,3,8),false,(132119/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[88, 148, 25, 7, 59, 151],⟨areaIndex (4,5,8),true,(3159/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[121, 24, 156, 44, 20, 21],⟨areaIndex (3,4,7),false,(265137/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(265137/1000000)⟩, ⟨areaIndex (4,5,8),true,(3159/31250)⟩, ⟨areaIndex (2,3,8),false,(132119/250000)⟩,
   ⟨areaIndex (1,5,8),true,(241053/1000000)⟩, ⟨areaIndex (1,2,8),false,(13411/20000)⟩, ⟨areaIndex (0,5,8),true,(123/800)⟩,
   ⟨areaIndex (0,1,8),true,(39389/250000)⟩, ⟨areaIndex (0,1,7),true,(114027/1000000)⟩, ⟨areaIndex (2,5,8),false,(121129/250000)⟩,
   ⟨areaIndex (2,3,8),true,(265827/1000000)⟩, ⟨areaIndex (1,5,8),false,(109779/200000)⟩, ⟨areaIndex (2,7,9),true,(11211/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[8, 40, 154, 157, 23, 32],⟨areaIndex (0,2,7),true,(62741/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 41, 155, 158, 62, 37],⟨areaIndex (2,4,7),true,(83437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 42, 156, 159, 162, 53, 17],⟨areaIndex (3,7,9),true,(74181/500000)⟩⟩, .regular ⟨.polynomial 30,[20, 43],⟨areaIndex (1,3,5),true,(178843/250000)⟩⟩,
   .regular ⟨.polynomial 31,[158, 20],⟨areaIndex (2,3,5),true,(723901/1000000)⟩⟩, .regular ⟨.polynomial 32,[159, 25],⟨areaIndex (2,4,5),true,(70103/100000)⟩⟩,
   .regular ⟨.polynomial 33,[13, 184, 172],⟨areaIndex (0,1,3),true,(300027/1000000)⟩⟩, .regular ⟨.polynomial 34,[6, 20, 161],⟨areaIndex (0,2,8),true,(5478/15625)⟩⟩,
   .regular ⟨.polynomial 35,[46, 13, 158],⟨areaIndex (0,3,5),true,(396491/1000000)⟩⟩, .regular ⟨.polynomial 36,[187, 182, 6],⟨areaIndex (0,3,9),true,(167181/500000)⟩⟩,
   .regular ⟨.polynomial 38,[24, 174, 8],⟨areaIndex (1,2,4),true,(3817/10000)⟩⟩, .regular ⟨.polynomial 39,[177, 175, 23],⟨areaIndex (1,3,4),true,(78227/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(78227/250000)⟩, ⟨areaIndex (1,2,4),true,(3817/10000)⟩, ⟨areaIndex (0,3,9),true,(167181/500000)⟩,
   ⟨areaIndex (0,3,5),true,(396491/1000000)⟩, ⟨areaIndex (0,2,8),true,(5478/15625)⟩, ⟨areaIndex (0,1,3),true,(300027/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(70103/100000)⟩, ⟨areaIndex (2,3,5),true,(723901/1000000)⟩, ⟨areaIndex (1,3,5),true,(178843/250000)⟩,
   ⟨areaIndex (3,7,9),true,(74181/500000)⟩, ⟨areaIndex (2,4,7),true,(83437/500000)⟩, ⟨areaIndex (0,2,7),true,(62741/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 40,[46, 15, 13],⟨areaIndex (1,4,5),true,(460191/1000000)⟩⟩, .regular ⟨.polynomial 41,[170, 24, 157],⟨areaIndex (2,5,9),true,(29811/100000)⟩⟩,
   .regular ⟨.polynomial 42,[164, 29, 157],⟨areaIndex (3,5,9),true,(67247/200000)⟩⟩, .regular ⟨.polynomial 4,[201, 9, 38, 4, 153],⟨areaIndex (1,2,5),true,(217357/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[39, 170, 8, 173, 24],⟨areaIndex (0,2,7),true,(130867/1000000)⟩⟩, .regular ⟨.polynomial 45,[6, 177, 186, 179, 41],⟨areaIndex (1,2,3),true,(77613/500000)⟩⟩,
   .regular ⟨.polynomial 57,[13, 172, 27, 175, 26],⟨areaIndex (2,3,7),true,(47493/250000)⟩⟩, .regular ⟨.polynomial 7,[13, 173, 55, 176, 27],⟨areaIndex (2,4,7),true,(83501/500000)⟩⟩,
   .regular ⟨.polynomial 46,[13, 173, 11, 8, 146],⟨areaIndex (0,3,4),true,(38369/250000)⟩⟩, .regular ⟨.polynomial 47,[44, 171, 12, 48, 111],⟨areaIndex (0,5,8),true,(19847/125000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 172, 18, 49, 112],⟨areaIndex (1,5,8),true,(123743/500000)⟩⟩, .regular ⟨.polynomial 10,[17, 173, 50, 176, 113],⟨areaIndex (4,5,8),true,(101157/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(101157/1000000)⟩, ⟨areaIndex (1,5,8),true,(123743/500000)⟩, ⟨areaIndex (0,5,8),true,(19847/125000)⟩,
   ⟨areaIndex (0,3,4),true,(38369/250000)⟩, ⟨areaIndex (2,4,7),true,(83501/500000)⟩, ⟨areaIndex (2,3,7),true,(47493/250000)⟩,
   ⟨areaIndex (1,2,3),true,(77613/500000)⟩, ⟨areaIndex (0,2,7),true,(130867/1000000)⟩, ⟨areaIndex (1,2,5),true,(217357/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(67247/200000)⟩, ⟨areaIndex (2,5,9),true,(29811/100000)⟩, ⟨areaIndex (1,4,5),true,(460191/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 58,[190, 4, 188, 5, 24],⟨areaIndex (1,2,7),true,(31303/250000)⟩⟩, .regular ⟨.polynomial 48,[182, 59, 179, 12, 52, 189, 155],⟨areaIndex (5,7,8),true,(103533/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[21, 43, 176, 1, 53, 192, 28],⟨areaIndex (1,5,7),true,(13849/62500)⟩⟩, .regular ⟨.polynomial 14,[6, 54, 179, 50, 202, 22, 149],⟨areaIndex (0,3,8),true,(161013/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[24, 182, 178, 3, 46, 185, 38],⟨areaIndex (2,3,7),true,(20143/100000)⟩⟩, .regular ⟨.polynomial 16,[211, 179, 204, 24, 21, 182, 164],⟨areaIndex (2,4,8),true,(17357/100000)⟩⟩,
   .regular ⟨.polynomial 17,[23, 6, 26, 205, 214, 182, 165],⟨areaIndex (1,4,8),true,(1199/10000)⟩⟩, .regular ⟨.polynomial 51,[14, 44, 185],⟨areaIndex (0,2,8),true,(355977/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 10, 182],⟨areaIndex (0,3,5),true,(412789/1000000)⟩⟩, .regular ⟨.polynomial 20,[208, 11, 9],⟨areaIndex (0,4,5),true,(352933/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[191, 188, 8],⟨areaIndex (2,5,8),true,(289533/1000000)⟩⟩, .regular ⟨.polynomial 23,[185, 51, 9],⟨areaIndex (3,5,7),true,(40073/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(40073/125000)⟩, ⟨areaIndex (2,5,8),true,(289533/1000000)⟩, ⟨areaIndex (0,4,5),true,(352933/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(412789/1000000)⟩, ⟨areaIndex (0,2,8),true,(355977/1000000)⟩, ⟨areaIndex (1,4,8),true,(1199/10000)⟩,
   ⟨areaIndex (2,4,8),true,(17357/100000)⟩, ⟨areaIndex (2,3,7),true,(20143/100000)⟩, ⟨areaIndex (0,3,8),true,(161013/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(13849/62500)⟩, ⟨areaIndex (5,7,8),true,(103533/1000000)⟩, ⟨areaIndex (1,2,7),true,(31303/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 54,[12, 56, 10],⟨areaIndex (4,5,7),true,(30587/100000)⟩⟩, .regular ⟨.polynomial 25,[31],⟨areaIndex (2,4,9),false,(29897/100000)⟩⟩,
   .regular ⟨.polynomial 28,[4],⟨areaIndex (0,2,5),true,(352933/1000000)⟩⟩, .regular ⟨.polynomial 29,[34],⟨areaIndex (3,4,5),false,(276099/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[34],⟨areaIndex (2,3,4),false,(29897/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[180, 12, 219, 24, 216, 11, 193],⟨areaIndex (4,7,8),true,(25417/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[176, 18, 20, 217, 35, 30, 38],⟨areaIndex (1,3,8),true,(70489/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[177, 19, 21, 218, 50, 207, 16],⟨areaIndex (1,7,8),true,(111153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[178, 20, 22, 219, 222, 56, 8],⟨areaIndex (3,7,8),true,(7951/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[179, 21, 23, 220, 35, 196, 30],⟨areaIndex (3,8,9),true,(7681/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[176, 26, 210, 21, 52, 14, 221],⟨areaIndex (0,7,8),true,(8651/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[51, 201, 3, 22, 35, 209, 199],⟨areaIndex (3,4,7),true,(127713/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(127713/1000000)⟩, ⟨areaIndex (0,7,8),true,(8651/62500)⟩, ⟨areaIndex (3,8,9),true,(7681/50000)⟩,
   ⟨areaIndex (3,7,8),true,(7951/62500)⟩, ⟨areaIndex (1,7,8),true,(111153/1000000)⟩, ⟨areaIndex (1,3,8),true,(70489/200000)⟩,
   ⟨areaIndex (4,7,8),true,(25417/250000)⟩, ⟨areaIndex (2,3,4),false,(29897/100000)⟩, ⟨areaIndex (3,4,5),false,(276099/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(352933/1000000)⟩, ⟨areaIndex (2,4,9),false,(29897/100000)⟩, ⟨areaIndex (4,5,7),true,(30587/100000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[174, 12, 21, 214, 217, 208, 34],⟨areaIndex (2,7,9),true,(14033/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[175, 199, 26, 6, 175],⟨areaIndex (1,5,8),false,(272363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[176, 200, 27, 7, 32, 45],⟨areaIndex (2,3,8),true,(272247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[177, 201, 28, 8, 35, 141],⟨areaIndex (2,5,8),false,(119639/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[142, 16, 209, 23, 238, 45, 236],⟨areaIndex (0,1,7),true,(114227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[143, 203, 18, 2, 239, 46, 237],⟨areaIndex (0,1,8),true,(159087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[144, 204, 19, 3, 15, 21],⟨areaIndex (0,5,8),true,(83979/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[145, 205, 20, 4, 186, 184],⟨areaIndex (1,2,8),false,(167547/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[146, 206, 21, 5, 40, 52],⟨areaIndex (1,5,8),true,(31331/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[147, 207, 22, 6, 147],⟨areaIndex (2,3,8),false,(524467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[148, 208, 23, 7, 52, 211],⟨areaIndex (4,5,8),true,(1587/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[181, 22, 216, 39, 18, 19],⟨areaIndex (3,4,7),false,(263099/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(263099/1000000)⟩, ⟨areaIndex (4,5,8),true,(1587/15625)⟩, ⟨areaIndex (2,3,8),false,(524467/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(31331/125000)⟩, ⟨areaIndex (1,2,8),false,(167547/250000)⟩, ⟨areaIndex (0,5,8),true,(83979/500000)⟩,
   ⟨areaIndex (0,1,8),true,(159087/1000000)⟩, ⟨areaIndex (0,1,7),true,(114227/1000000)⟩, ⟨areaIndex (2,5,8),false,(119639/250000)⟩,
   ⟨areaIndex (2,3,8),true,(272247/1000000)⟩, ⟨areaIndex (1,5,8),false,(272363/500000)⟩, ⟨areaIndex (2,7,9),true,(14033/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[8, 34, 214, 217, 21, 28],⟨areaIndex (0,2,7),true,(27553/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 35, 215, 218, 55, 31],⟨areaIndex (2,4,7),true,(33993/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 36, 216, 219, 222, 47, 16],⟨areaIndex (3,7,9),true,(152049/1000000)⟩⟩, .regular ⟨.polynomial 30,[19, 37],⟨areaIndex (1,3,5),true,(11274/15625)⟩⟩,
   .regular ⟨.polynomial 31,[218, 19],⟨areaIndex (2,3,5),true,(363533/500000)⟩⟩, .regular ⟨.polynomial 32,[219, 23],⟨areaIndex (2,4,5),true,(350759/500000)⟩⟩,
   .regular ⟨.polynomial 33,[13, 244, 232],⟨areaIndex (0,1,3),true,(300227/1000000)⟩⟩, .regular ⟨.polynomial 34,[6, 20, 221],⟨areaIndex (0,2,8),true,(369181/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[40, 13, 218],⟨areaIndex (0,3,5),true,(421971/1000000)⟩⟩, .regular ⟨.polynomial 36,[247, 242, 6],⟨areaIndex (0,3,9),true,(338049/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[45, 234, 8],⟨areaIndex (1,2,4),true,(388177/1000000)⟩⟩, .regular ⟨.polynomial 39,[237, 235, 23],⟨areaIndex (1,3,4),true,(313713/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(313713/1000000)⟩, ⟨areaIndex (1,2,4),true,(388177/1000000)⟩, ⟨areaIndex (0,3,9),true,(338049/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(421971/1000000)⟩, ⟨areaIndex (0,2,8),true,(369181/1000000)⟩, ⟨areaIndex (0,1,3),true,(300227/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(350759/500000)⟩, ⟨areaIndex (2,3,5),true,(363533/500000)⟩, ⟨areaIndex (1,3,5),true,(11274/15625)⟩,
   ⟨areaIndex (3,7,9),true,(152049/1000000)⟩, ⟨areaIndex (2,4,7),true,(33993/200000)⟩, ⟨areaIndex (0,2,7),true,(27553/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 40,[41, 15, 13],⟨areaIndex (1,4,5),true,(118029/250000)⟩⟩, .regular ⟨.polynomial 41,[230, 24, 217],⟨areaIndex (2,5,9),true,(37283/125000)⟩⟩,
   .regular ⟨.polynomial 42,[224, 28, 217],⟨areaIndex (3,5,9),true,(16981/50000)⟩⟩, .regular ⟨.polynomial 4,[261, 9, 36, 4, 213],⟨areaIndex (1,2,5),true,(7169/31250)⟩⟩,
   .regular ⟨.polynomial 56,[37, 230, 8, 233, 24],⟨areaIndex (0,2,7),true,(140331/1000000)⟩⟩, .regular ⟨.polynomial 45,[6, 237, 246, 239, 39],⟨areaIndex (1,2,3),true,(157587/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[12, 232, 48, 235, 26],⟨areaIndex (2,4,7),true,(170059/1000000)⟩⟩, .regular ⟨.polynomial 46,[12, 232, 10, 7, 205],⟨areaIndex (0,3,4),true,(16189/100000)⟩⟩,
   .regular ⟨.polynomial 47,[41, 230, 11, 45, 170],⟨areaIndex (0,5,8),true,(17089/100000)⟩⟩, .regular ⟨.polynomial 9,[5, 231, 17, 46, 171],⟨areaIndex (1,5,8),true,(253851/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 232, 47, 235, 172],⟨areaIndex (4,5,8),true,(50809/500000)⟩⟩, .regular ⟨.polynomial 58,[249, 4, 247, 54, 23],⟨areaIndex (1,2,7),true,(131313/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(131313/1000000)⟩, ⟨areaIndex (4,5,8),true,(50809/500000)⟩, ⟨areaIndex (1,5,8),true,(253851/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(17089/100000)⟩, ⟨areaIndex (0,3,4),true,(16189/100000)⟩, ⟨areaIndex (2,4,7),true,(170059/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(157587/1000000)⟩, ⟨areaIndex (0,2,7),true,(140331/1000000)⟩, ⟨areaIndex (1,2,5),true,(7169/31250)⟩,
   ⟨areaIndex (3,5,9),true,(16981/50000)⟩, ⟨areaIndex (2,5,9),true,(37283/125000)⟩, ⟨areaIndex (1,4,5),true,(118029/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 48,[241, 53, 238, 11, 49, 248, 214],⟨areaIndex (5,7,8),true,(21133/200000)⟩⟩, .regular ⟨.polynomial 13,[20, 41, 235, 1, 50, 251, 27],⟨areaIndex (1,5,7),true,(57179/250000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 51, 238, 47, 261, 21, 208],⟨areaIndex (0,3,8),true,(167101/1000000)⟩⟩, .regular ⟨.polynomial 15,[23, 241, 237, 3, 44, 244, 37],⟨areaIndex (2,3,7),true,(205777/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[270, 238, 263, 23, 20, 241, 223],⟨areaIndex (2,4,8),true,(175869/1000000)⟩⟩, .regular ⟨.polynomial 17,[22, 6, 25, 264, 273, 241, 224],⟨areaIndex (1,4,8),true,(120731/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 43, 244],⟨areaIndex (0,2,8),true,(371747/1000000)⟩⟩, .regular ⟨.polynomial 19,[4, 10, 241],⟨areaIndex (0,3,5),true,(430991/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[267, 11, 9],⟨areaIndex (0,4,5),true,(91377/250000)⟩⟩, .regular ⟨.polynomial 53,[250, 247, 8],⟨areaIndex (2,5,8),true,(58333/200000)⟩⟩,
   .regular ⟨.polynomial 23,[244, 49, 9],⟨areaIndex (3,5,7),true,(325881/1000000)⟩⟩, .regular ⟨.polynomial 54,[12, 53, 10],⟨areaIndex (4,5,7),true,(308951/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(308951/1000000)⟩, ⟨areaIndex (3,5,7),true,(325881/1000000)⟩, ⟨areaIndex (2,5,8),true,(58333/200000)⟩,
   ⟨areaIndex (0,4,5),true,(91377/250000)⟩, ⟨areaIndex (0,3,5),true,(430991/1000000)⟩, ⟨areaIndex (0,2,8),true,(371747/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(120731/1000000)⟩, ⟨areaIndex (2,4,8),true,(175869/1000000)⟩, ⟨areaIndex (2,3,7),true,(205777/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(167101/1000000)⟩, ⟨areaIndex (1,5,7),true,(57179/250000)⟩, ⟨areaIndex (5,7,8),true,(21133/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 25,[30],⟨areaIndex (2,4,9),false,(149241/500000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (0,2,5),true,(91377/250000)⟩⟩,
   .regular ⟨.polynomial 29,[33],⟨areaIndex (3,4,5),false,(136467/500000)⟩⟩, .regular ⟨.polynomial 55,[33],⟨areaIndex (2,3,4),false,(149241/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[239, 12, 278, 23, 275, 11, 252],⟨areaIndex (4,7,8),true,(25479/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[235, 18, 20, 276, 34, 29, 37],⟨areaIndex (1,3,8),true,(70739/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[236, 19, 21, 277, 49, 266, 16],⟨areaIndex (1,7,8),true,(56023/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[237, 20, 22, 278, 281, 55, 8],⟨areaIndex (3,7,8),true,(64279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[238, 21, 23, 279, 34, 255, 29],⟨areaIndex (3,8,9),true,(38663/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[235, 26, 269, 21, 51, 14, 280],⟨areaIndex (0,7,8),true,(4403/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[50, 260, 3, 22, 34, 268, 258],⟨areaIndex (3,4,7),true,(63939/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[233, 12, 21, 273, 276, 267, 33],⟨areaIndex (2,7,9),true,(112279/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(112279/1000000)⟩, ⟨areaIndex (3,4,7),true,(63939/500000)⟩, ⟨areaIndex (0,7,8),true,(4403/31250)⟩,
   ⟨areaIndex (3,8,9),true,(38663/250000)⟩, ⟨areaIndex (3,7,8),true,(64279/500000)⟩, ⟨areaIndex (1,7,8),true,(56023/500000)⟩,
   ⟨areaIndex (1,3,8),true,(70739/200000)⟩, ⟨areaIndex (4,7,8),true,(25479/250000)⟩, ⟨areaIndex (2,3,4),false,(149241/500000)⟩,
   ⟨areaIndex (3,4,5),false,(136467/500000)⟩, ⟨areaIndex (0,2,5),true,(91377/250000)⟩, ⟨areaIndex (2,4,9),false,(149241/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[234, 258, 26, 6, 234],⟨areaIndex (1,5,8),false,(135869/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[235, 259, 27, 7, 31, 44],⟨areaIndex (2,3,8),true,(274513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[236, 260, 28, 8, 34, 200],⟨areaIndex (2,5,8),false,(476279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[201, 16, 268, 23, 297, 44, 295],⟨areaIndex (0,1,7),true,(14281/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[202, 262, 18, 2, 298, 45, 296],⟨areaIndex (0,1,8),true,(79819/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[203, 263, 19, 3, 15, 21],⟨areaIndex (0,5,8),true,(176071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[204, 264, 20, 4, 245, 243],⟨areaIndex (1,2,8),false,(167499/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[205, 265, 21, 5, 39, 51],⟨areaIndex (1,5,8),true,(255547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[206, 266, 22, 6, 206],⟨areaIndex (2,3,8),false,(104467/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[207, 267, 23, 7, 51, 270],⟨areaIndex (4,5,8),true,(25459/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[240, 22, 275, 39, 18, 19],⟨areaIndex (3,4,7),false,(262067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[8, 34, 273, 276, 21, 28],⟨areaIndex (0,2,7),true,(143959/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(143959/1000000)⟩, ⟨areaIndex (3,4,7),false,(262067/1000000)⟩, ⟨areaIndex (4,5,8),true,(25459/250000)⟩,
   ⟨areaIndex (2,3,8),false,(104467/200000)⟩, ⟨areaIndex (1,5,8),true,(255547/1000000)⟩, ⟨areaIndex (1,2,8),false,(167499/250000)⟩,
   ⟨areaIndex (0,5,8),true,(176071/1000000)⟩, ⟨areaIndex (0,1,8),true,(79819/500000)⟩, ⟨areaIndex (0,1,7),true,(14281/125000)⟩,
   ⟨areaIndex (2,5,8),false,(476279/1000000)⟩, ⟨areaIndex (2,3,8),true,(274513/1000000)⟩, ⟨areaIndex (1,5,8),false,(135869/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 35, 274, 277, 54, 31],⟨areaIndex (2,4,7),true,(171321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 36, 275, 278, 281, 46, 16],⟨areaIndex (3,7,9),true,(76597/500000)⟩⟩,
   .regular ⟨.polynomial 30,[19, 37],⟨areaIndex (1,3,5),true,(724561/1000000)⟩⟩, .regular ⟨.polynomial 31,[277, 19],⟨areaIndex (2,3,5),true,(91051/125000)⟩⟩,
   .regular ⟨.polynomial 32,[278, 23],⟨areaIndex (2,4,5),true,(350883/500000)⟩⟩, .regular ⟨.polynomial 33,[13, 303, 291],⟨areaIndex (0,1,3),true,(37531/125000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 20, 280],⟨areaIndex (0,2,8),true,(75571/200000)⟩⟩, .regular ⟨.polynomial 35,[40, 13, 277],⟨areaIndex (0,3,5),true,(109043/250000)⟩⟩,
   .regular ⟨.polynomial 36,[306, 301, 6],⟨areaIndex (0,3,9),true,(169597/500000)⟩⟩, .regular ⟨.polynomial 38,[45, 293, 8],⟨areaIndex (1,2,4),true,(197817/500000)⟩⟩,
   .regular ⟨.polynomial 39,[296, 294, 23],⟨areaIndex (1,3,4),true,(156939/500000)⟩⟩, .regular ⟨.polynomial 40,[41, 15, 13],⟨areaIndex (1,4,5),true,(239057/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(239057/500000)⟩, ⟨areaIndex (1,3,4),true,(156939/500000)⟩, ⟨areaIndex (1,2,4),true,(197817/500000)⟩,
   ⟨areaIndex (0,3,9),true,(169597/500000)⟩, ⟨areaIndex (0,3,5),true,(109043/250000)⟩, ⟨areaIndex (0,2,8),true,(75571/200000)⟩,
   ⟨areaIndex (0,1,3),true,(37531/125000)⟩, ⟨areaIndex (2,4,5),true,(350883/500000)⟩, ⟨areaIndex (2,3,5),true,(91051/125000)⟩,
   ⟨areaIndex (1,3,5),true,(724561/1000000)⟩, ⟨areaIndex (3,7,9),true,(76597/500000)⟩, ⟨areaIndex (2,4,7),true,(171321/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 41,[289, 24, 276],⟨areaIndex (2,5,9),true,(298279/1000000)⟩⟩, .regular ⟨.polynomial 42,[283, 28, 276],⟨areaIndex (3,5,9),true,(85163/250000)⟩⟩,
   .regular ⟨.polynomial 4,[320, 9, 36, 4, 272],⟨areaIndex (1,2,5),true,(238063/1000000)⟩⟩, .regular ⟨.polynomial 56,[37, 289, 8, 292, 24],⟨areaIndex (0,2,7),true,(145151/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 296, 305, 298, 39],⟨areaIndex (1,2,3),true,(20021/125000)⟩⟩, .regular ⟨.polynomial 7,[12, 291, 48, 294, 26],⟨areaIndex (2,4,7),true,(17137/100000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 291, 10, 7, 264],⟨areaIndex (0,3,4),true,(2601/15625)⟩⟩, .regular ⟨.polynomial 47,[41, 289, 11, 45, 229],⟨areaIndex (0,5,8),true,(177737/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[5, 290, 17, 46, 230],⟨areaIndex (1,5,8),true,(257407/1000000)⟩⟩, .regular ⟨.polynomial 10,[16, 291, 47, 294, 231],⟨areaIndex (4,5,8),true,(50931/500000)⟩⟩,
   .regular ⟨.polynomial 58,[308, 4, 306, 54, 23],⟨areaIndex (1,2,7),true,(66919/500000)⟩⟩, .regular ⟨.polynomial 48,[300, 53, 297, 11, 49, 307, 273],⟨areaIndex (5,7,8),true,(106739/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(106739/1000000)⟩, ⟨areaIndex (1,2,7),true,(66919/500000)⟩, ⟨areaIndex (4,5,8),true,(50931/500000)⟩,
   ⟨areaIndex (1,5,8),true,(257407/1000000)⟩, ⟨areaIndex (0,5,8),true,(177737/1000000)⟩, ⟨areaIndex (0,3,4),true,(2601/15625)⟩,
   ⟨areaIndex (2,4,7),true,(17137/100000)⟩, ⟨areaIndex (1,2,3),true,(20021/125000)⟩, ⟨areaIndex (0,2,7),true,(145151/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(238063/1000000)⟩, ⟨areaIndex (3,5,9),true,(85163/250000)⟩, ⟨areaIndex (2,5,9),true,(298279/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 13,[20, 41, 294, 1, 50, 310, 27],⟨areaIndex (1,5,7),true,(23201/100000)⟩⟩, .regular ⟨.polynomial 14,[6, 51, 297, 47, 320, 21, 267],⟨areaIndex (0,3,8),true,(170473/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[23, 300, 296, 3, 44, 303, 37],⟨areaIndex (2,3,7),true,(103707/500000)⟩⟩, .regular ⟨.polynomial 16,[329, 297, 322, 23, 20, 300, 282],⟨areaIndex (2,4,8),true,(176927/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[22, 6, 25, 323, 332, 300, 283],⟨areaIndex (1,4,8),true,(7571/62500)⟩⟩, .regular ⟨.polynomial 51,[13, 43, 303],⟨areaIndex (0,2,8),true,(379047/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 10, 300],⟨areaIndex (0,3,5),true,(44121/100000)⟩⟩, .regular ⟨.polynomial 20,[326, 11, 9],⟨areaIndex (0,4,5),true,(372599/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[309, 306, 8],⟨areaIndex (2,5,8),true,(292739/1000000)⟩⟩, .regular ⟨.polynomial 23,[303, 49, 9],⟨areaIndex (3,5,7),true,(328297/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[29],⟨areaIndex (2,4,9),false,(149117/500000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (0,2,5),true,(372599/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(372599/1000000)⟩, ⟨areaIndex (2,4,9),false,(149117/500000)⟩, ⟨areaIndex (3,5,7),true,(328297/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(292739/1000000)⟩, ⟨areaIndex (0,4,5),true,(372599/1000000)⟩, ⟨areaIndex (0,3,5),true,(44121/100000)⟩,
   ⟨areaIndex (0,2,8),true,(379047/1000000)⟩, ⟨areaIndex (1,4,8),true,(7571/62500)⟩, ⟨areaIndex (2,4,8),true,(176927/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(103707/500000)⟩, ⟨areaIndex (0,3,8),true,(170473/1000000)⟩, ⟨areaIndex (1,5,7),true,(23201/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 29,[32],⟨areaIndex (3,4,5),false,(33949/125000)⟩⟩, .regular ⟨.polynomial 55,[32],⟨areaIndex (2,3,4),false,(149117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[297, 11, 336, 22, 333, 10, 310],⟨areaIndex (4,7,8),true,(10203/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[293, 17, 19, 334, 33, 28, 36],⟨areaIndex (1,3,8),true,(88557/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[294, 18, 20, 335, 48, 324, 15],⟨areaIndex (1,7,8),true,(112451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[295, 19, 21, 336, 339, 54, 7],⟨areaIndex (3,7,8),true,(16149/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[296, 20, 22, 337, 33, 313, 28],⟨areaIndex (3,8,9),true,(38751/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[293, 25, 327, 20, 50, 13, 338],⟨areaIndex (0,7,8),true,(28401/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[49, 318, 3, 21, 33, 326, 316],⟨areaIndex (3,4,7),true,(63963/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[291, 11, 20, 331, 334, 325, 32],⟨areaIndex (2,7,9),true,(2807/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[292, 316, 25, 6, 292],⟨areaIndex (1,5,8),false,(542943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[293, 317, 26, 7, 30, 43],⟨areaIndex (2,3,8),true,(275627/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(275627/1000000)⟩, ⟨areaIndex (1,5,8),false,(542943/1000000)⟩, ⟨areaIndex (2,7,9),true,(2807/25000)⟩,
   ⟨areaIndex (3,4,7),true,(63963/500000)⟩, ⟨areaIndex (0,7,8),true,(28401/200000)⟩, ⟨areaIndex (3,8,9),true,(38751/250000)⟩,
   ⟨areaIndex (3,7,8),true,(16149/125000)⟩, ⟨areaIndex (1,7,8),true,(112451/1000000)⟩, ⟨areaIndex (1,3,8),true,(88557/250000)⟩,
   ⟨areaIndex (4,7,8),true,(10203/100000)⟩, ⟨areaIndex (2,3,4),false,(149117/500000)⟩, ⟨areaIndex (3,4,5),false,(33949/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[294, 318, 27, 8, 33, 258],⟨areaIndex (2,5,8),false,(237489/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[259, 15, 326, 22, 355, 43, 353],⟨areaIndex (0,1,7),true,(457/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[260, 16, 327, 23, 12, 13],⟨areaIndex (3,4,7),false,(130781/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[261, 321, 18, 3, 357, 45, 355],⟨areaIndex (0,1,8),true,(15989/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[262, 322, 19, 4, 16, 21],⟨areaIndex (0,5,8),true,(180607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[263, 323, 20, 5, 304, 302],⟨areaIndex (1,2,8),false,(669899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[264, 324, 21, 6, 39, 51],⟨areaIndex (1,5,8),true,(51653/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[265, 325, 22, 7, 265],⟨areaIndex (2,3,8),false,(521261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[266, 326, 23, 8, 51, 329],⟨areaIndex (4,5,8),true,(25493/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[8, 33, 331, 334, 21, 27],⟨areaIndex (0,2,7),true,(147171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 34, 332, 335, 53, 30],⟨areaIndex (2,4,7),true,(86023/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 35, 333, 336, 339, 45, 16],⟨areaIndex (3,7,9),true,(15363/100000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(15363/100000)⟩, ⟨areaIndex (2,4,7),true,(86023/500000)⟩, ⟨areaIndex (0,2,7),true,(147171/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(25493/250000)⟩, ⟨areaIndex (2,3,8),false,(521261/1000000)⟩, ⟨areaIndex (1,5,8),true,(51653/200000)⟩,
   ⟨areaIndex (1,2,8),false,(669899/1000000)⟩, ⟨areaIndex (0,5,8),true,(180607/1000000)⟩, ⟨areaIndex (0,1,8),true,(15989/100000)⟩,
   ⟨areaIndex (3,4,7),false,(130781/500000)⟩, ⟨areaIndex (0,1,7),true,(457/4000)⟩, ⟨areaIndex (2,5,8),false,(237489/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 30,[19, 36],⟨areaIndex (1,3,5),true,(18151/25000)⟩⟩, .regular ⟨.polynomial 31,[335, 19],⟨areaIndex (2,3,5),true,(364521/500000)⟩⟩,
   .regular ⟨.polynomial 32,[336, 23],⟨areaIndex (2,4,5),true,(17547/25000)⟩⟩, .regular ⟨.polynomial 33,[13, 361, 349],⟨areaIndex (0,1,3),true,(1201/4000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 20, 338],⟨areaIndex (0,2,8),true,(11943/31250)⟩⟩, .regular ⟨.polynomial 35,[39, 12, 335],⟨areaIndex (0,3,5),true,(5551/12500)⟩⟩,
   .regular ⟨.polynomial 36,[364, 359, 6],⟨areaIndex (0,3,9),true,(33963/100000)⟩⟩, .regular ⟨.polynomial 38,[44, 351, 8],⟨areaIndex (1,2,4),true,(99721/250000)⟩⟩,
   .regular ⟨.polynomial 59,[45, 27, 342],⟨areaIndex (1,2,8),true,(339289/1000000)⟩⟩, .regular ⟨.polynomial 39,[355, 353, 24],⟨areaIndex (1,3,4),true,(156963/500000)⟩⟩,
   .regular ⟨.polynomial 40,[41, 15, 13],⟨areaIndex (1,4,5),true,(481373/1000000)⟩⟩, .regular ⟨.polynomial 41,[348, 25, 335],⟨areaIndex (2,5,9),true,(7457/25000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(7457/25000)⟩, ⟨areaIndex (1,4,5),true,(481373/1000000)⟩, ⟨areaIndex (1,3,4),true,(156963/500000)⟩,
   ⟨areaIndex (1,2,8),true,(339289/1000000)⟩, ⟨areaIndex (1,2,4),true,(99721/250000)⟩, ⟨areaIndex (0,3,9),true,(33963/100000)⟩,
   ⟨areaIndex (0,3,5),true,(5551/12500)⟩, ⟨areaIndex (0,2,8),true,(11943/31250)⟩, ⟨areaIndex (0,1,3),true,(1201/4000)⟩,
   ⟨areaIndex (2,4,5),true,(17547/25000)⟩, ⟨areaIndex (2,3,5),true,(364521/500000)⟩, ⟨areaIndex (1,3,5),true,(18151/25000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 42,[342, 29, 335],⟨areaIndex (3,5,9),true,(85251/250000)⟩⟩, .regular ⟨.polynomial 4,[379, 10, 37, 5, 331],⟨areaIndex (1,2,5),true,(242631/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[38, 348, 9, 351, 25],⟨areaIndex (0,2,7),true,(147783/1000000)⟩⟩, .regular ⟨.polynomial 45,[7, 355, 364, 357, 40],⟨areaIndex (1,2,3),true,(80657/500000)⟩⟩,
   .regular ⟨.polynomial 7,[13, 350, 48, 353, 27],⟨areaIndex (2,4,7),true,(172069/1000000)⟩⟩, .regular ⟨.polynomial 46,[13, 350, 11, 7, 323],⟨areaIndex (0,3,4),true,(5281/31250)⟩⟩,
   .regular ⟨.polynomial 47,[42, 348, 12, 45, 288],⟨areaIndex (0,5,8),true,(181533/1000000)⟩⟩, .regular ⟨.polynomial 10,[16, 349, 46, 352, 289],⟨areaIndex (4,5,8),true,(3187/31250)⟩⟩,
   .regular ⟨.polynomial 58,[366, 3, 364, 53, 29],⟨areaIndex (1,2,7),true,(134927/1000000)⟩⟩, .regular ⟨.polynomial 60,[12, 351, 41, 48, 25],⟨areaIndex (1,5,8),true,(259467/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[359, 53, 356, 11, 49, 366, 332],⟨areaIndex (5,7,8),true,(107307/1000000)⟩⟩, .regular ⟨.polynomial 13,[21, 42, 353, 2, 50, 369, 27],⟨areaIndex (1,5,7),true,(29197/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(29197/125000)⟩, ⟨areaIndex (5,7,8),true,(107307/1000000)⟩, ⟨areaIndex (1,5,8),true,(259467/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(134927/1000000)⟩, ⟨areaIndex (4,5,8),true,(3187/31250)⟩, ⟨areaIndex (0,5,8),true,(181533/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(5281/31250)⟩, ⟨areaIndex (2,4,7),true,(172069/1000000)⟩, ⟨areaIndex (1,2,3),true,(80657/500000)⟩,
   ⟨areaIndex (0,2,7),true,(147783/1000000)⟩, ⟨areaIndex (1,2,5),true,(242631/1000000)⟩, ⟨areaIndex (3,5,9),true,(85251/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 14,[6, 51, 356, 48, 379, 22, 326],⟨areaIndex (0,3,8),true,(172331/1000000)⟩⟩, .regular ⟨.polynomial 15,[24, 359, 355, 4, 45, 362, 38],⟨areaIndex (2,3,7),true,(208149/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[388, 356, 381, 24, 21, 359, 341],⟨areaIndex (2,4,8),true,(177451/1000000)⟩⟩, .regular ⟨.polynomial 17,[23, 7, 26, 382, 391, 359, 342],⟨areaIndex (1,4,8),true,(60667/500000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 44, 362],⟨areaIndex (0,2,8),true,(95697/250000)⟩⟩, .regular ⟨.polynomial 19,[4, 10, 359],⟨areaIndex (0,3,5),true,(27929/62500)⟩⟩,
   .regular ⟨.polynomial 20,[385, 11, 10],⟨areaIndex (0,4,5),true,(376517/1000000)⟩⟩, .regular ⟨.polynomial 53,[368, 365, 8],⟨areaIndex (2,5,8),true,(293307/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[362, 50, 9],⟨areaIndex (3,5,7),true,(329499/1000000)⟩⟩, .regular ⟨.polynomial 25,[30],⟨areaIndex (2,4,9),false,(7453/25000)⟩⟩,
   .regular ⟨.polynomial 28,[3],⟨areaIndex (0,2,5),true,(376517/1000000)⟩⟩, .regular ⟨.polynomial 29,[33],⟨areaIndex (3,4,5),false,(135479/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(135479/500000)⟩, ⟨areaIndex (0,2,5),true,(376517/1000000)⟩, ⟨areaIndex (2,4,9),false,(7453/25000)⟩,
   ⟨areaIndex (3,5,7),true,(329499/1000000)⟩, ⟨areaIndex (2,5,8),true,(293307/1000000)⟩, ⟨areaIndex (0,4,5),true,(376517/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(27929/62500)⟩, ⟨areaIndex (0,2,8),true,(95697/250000)⟩, ⟨areaIndex (1,4,8),true,(60667/500000)⟩,
   ⟨areaIndex (2,4,8),true,(177451/1000000)⟩, ⟨areaIndex (2,3,7),true,(208149/1000000)⟩, ⟨areaIndex (0,3,8),true,(172331/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 55,[33],⟨areaIndex (2,3,4),false,(7453/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[356, 11, 395, 22, 392, 10, 369],⟨areaIndex (4,7,8),true,(51043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[352, 18, 19, 393, 34, 28, 37],⟨areaIndex (1,3,8),true,(88621/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[353, 19, 20, 394, 49, 383, 15],⟨areaIndex (1,7,8),true,(56321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[354, 20, 21, 395, 398, 55, 7],⟨areaIndex (3,7,8),true,(64759/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[355, 21, 22, 396, 34, 372, 28],⟨areaIndex (3,8,9),true,(77571/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[352, 25, 386, 21, 50, 13, 397],⟨areaIndex (0,7,8),true,(142569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[49, 377, 3, 22, 33, 385, 375],⟨areaIndex (3,4,7),true,(25589/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[350, 374, 22, 5, 350],⟨areaIndex (1,5,8),false,(542687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[351, 375, 23, 6, 29, 43],⟨areaIndex (2,3,8),true,(5523/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[352, 376, 24, 7, 32, 316],⟨areaIndex (2,5,8),false,(94863/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[317, 14, 384, 21, 10, 11],⟨areaIndex (3,4,7),false,(261319/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(261319/1000000)⟩, ⟨areaIndex (2,5,8),false,(94863/200000)⟩, ⟨areaIndex (2,3,8),true,(5523/20000)⟩,
   ⟨areaIndex (1,5,8),false,(542687/1000000)⟩, ⟨areaIndex (3,4,7),true,(25589/200000)⟩, ⟨areaIndex (0,7,8),true,(142569/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(77571/500000)⟩, ⟨areaIndex (3,7,8),true,(64759/500000)⟩, ⟨areaIndex (1,7,8),true,(56321/500000)⟩,
   ⟨areaIndex (1,3,8),true,(88621/250000)⟩, ⟨areaIndex (4,7,8),true,(51043/500000)⟩, ⟨areaIndex (2,3,4),false,(7453/25000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[318, 378, 16, 2, 414, 44, 412],⟨areaIndex (0,1,8),true,(8001/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[319, 379, 17, 3, 14, 19],⟨areaIndex (0,5,8),true,(91557/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[320, 380, 18, 4, 361, 359],⟨areaIndex (1,2,8),false,(83731/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[321, 381, 19, 5, 37, 50],⟨areaIndex (1,5,8),true,(129833/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[322, 382, 20, 6, 322],⟨areaIndex (2,3,8),false,(520693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[323, 383, 21, 7, 50, 386],⟨areaIndex (4,5,8),true,(51021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[7, 31, 388, 391, 19, 25],⟨areaIndex (0,2,7),true,(74439/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 32, 389, 392, 52, 28],⟨areaIndex (2,4,7),true,(43103/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 33, 390, 393, 396, 43, 14],⟨areaIndex (3,7,9),true,(153811/1000000)⟩⟩, .regular ⟨.polynomial 30,[17, 34],⟨areaIndex (1,3,5),true,(726799/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[392, 17],⟨areaIndex (2,3,5),true,(91171/125000)⟩⟩, .regular ⟨.polynomial 32,[393, 21],⟨areaIndex (2,4,5),true,(43871/62500)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(43871/62500)⟩, ⟨areaIndex (2,3,5),true,(91171/125000)⟩, ⟨areaIndex (1,3,5),true,(726799/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(153811/1000000)⟩, ⟨areaIndex (2,4,7),true,(43103/250000)⟩, ⟨areaIndex (0,2,7),true,(74439/500000)⟩,
   ⟨areaIndex (4,5,8),true,(51021/500000)⟩, ⟨areaIndex (2,3,8),false,(520693/1000000)⟩, ⟨areaIndex (1,5,8),true,(129833/500000)⟩,
   ⟨areaIndex (1,2,8),false,(83731/125000)⟩, ⟨areaIndex (0,5,8),true,(91557/500000)⟩, ⟨areaIndex (0,1,8),true,(8001/50000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 34,[5, 17, 394],⟨areaIndex (0,2,8),true,(384447/1000000)⟩⟩, .regular ⟨.polynomial 35,[36, 11, 391],⟨areaIndex (0,3,5),true,(89689/200000)⟩⟩,
   .regular ⟨.polynomial 36,[420, 415, 5],⟨areaIndex (0,3,9),true,(339811/1000000)⟩⟩, .regular ⟨.polynomial 38,[42, 407, 7],⟨areaIndex (1,2,4),true,(400339/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[43, 24, 398],⟨areaIndex (1,2,8),true,(340569/1000000)⟩⟩, .regular ⟨.polynomial 39,[411, 409, 21],⟨areaIndex (1,3,4),true,(62789/200000)⟩⟩,
   .regular ⟨.polynomial 40,[38, 14, 12],⟨areaIndex (1,4,5),true,(241521/500000)⟩⟩, .regular ⟨.polynomial 42,[397, 25, 390],⟨areaIndex (3,5,9),true,(170571/500000)⟩⟩,
   .regular ⟨.polynomial 4,[434, 8, 33, 4, 386],⟨areaIndex (1,2,5),true,(245031/1000000)⟩⟩, .regular ⟨.polynomial 56,[34, 403, 8, 406, 22],⟨areaIndex (0,2,7),true,(149203/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 410, 419, 412, 36],⟨areaIndex (1,2,3),true,(16183/100000)⟩⟩, .regular ⟨.polynomial 7,[11, 405, 44, 408, 24],⟨areaIndex (2,4,7),true,(172423/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(172423/1000000)⟩, ⟨areaIndex (1,2,3),true,(16183/100000)⟩, ⟨areaIndex (0,2,7),true,(149203/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(245031/1000000)⟩, ⟨areaIndex (3,5,9),true,(170571/500000)⟩, ⟨areaIndex (1,4,5),true,(241521/500000)⟩,
   ⟨areaIndex (1,3,4),true,(62789/200000)⟩, ⟨areaIndex (1,2,8),true,(340569/1000000)⟩, ⟨areaIndex (1,2,4),true,(400339/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(339811/1000000)⟩, ⟨areaIndex (0,3,5),true,(89689/200000)⟩, ⟨areaIndex (0,2,8),true,(384447/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 46,[68, 405, 10, 6, 378],⟨areaIndex (0,3,4),true,(34077/200000)⟩⟩, .regular ⟨.polynomial 47,[38, 403, 11, 41, 343],⟨areaIndex (0,5,8),true,(1469/8000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 404, 42, 407, 344],⟨areaIndex (4,5,8),true,(3189/31250)⟩⟩, .regular ⟨.polynomial 58,[421, 3, 419, 49, 27],⟨areaIndex (1,2,7),true,(1693/12500)⟩⟩,
   .regular ⟨.polynomial 60,[11, 406, 37, 44, 23],⟨areaIndex (1,5,8),true,(260509/1000000)⟩⟩, .regular ⟨.polynomial 48,[414, 49, 411, 10, 45, 421, 387],⟨areaIndex (5,7,8),true,(107599/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[19, 38, 408, 2, 46, 424, 25],⟨areaIndex (1,5,7),true,(117181/500000)⟩⟩, .regular ⟨.polynomial 14,[6, 47, 411, 44, 434, 20, 381],⟨areaIndex (0,3,8),true,(173351/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[22, 414, 410, 4, 41, 417, 35],⟨areaIndex (2,3,7),true,(208509/1000000)⟩⟩, .regular ⟨.polynomial 16,[443, 411, 436, 22, 20, 414, 396],⟨areaIndex (2,4,8),true,(7109/40000)⟩⟩,
   .regular ⟨.polynomial 17,[78, 7, 24, 437, 446, 414, 397],⟨areaIndex (1,4,8),true,(121437/1000000)⟩⟩, .regular ⟨.polynomial 51,[13, 40, 417],⟨areaIndex (0,2,8),true,(96193/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(96193/250000)⟩, ⟨areaIndex (1,4,8),true,(121437/1000000)⟩, ⟨areaIndex (2,4,8),true,(7109/40000)⟩,
   ⟨areaIndex (2,3,7),true,(208509/1000000)⟩, ⟨areaIndex (0,3,8),true,(173351/1000000)⟩, ⟨areaIndex (1,5,7),true,(117181/500000)⟩,
   ⟨areaIndex (5,7,8),true,(107599/1000000)⟩, ⟨areaIndex (1,5,8),true,(260509/1000000)⟩, ⟨areaIndex (1,2,7),true,(1693/12500)⟩,
   ⟨areaIndex (4,5,8),true,(3189/31250)⟩, ⟨areaIndex (0,5,8),true,(1469/8000)⟩, ⟨areaIndex (0,3,4),true,(34077/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 19,[4, 10, 414],⟨areaIndex (0,3,5),true,(56247/125000)⟩⟩, .regular ⟨.polynomial 20,[440, 11, 10],⟨areaIndex (0,4,5),true,(378673/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[423, 420, 8],⟨areaIndex (2,5,8),true,(293599/1000000)⟩⟩, .regular ⟨.polynomial 23,[417, 46, 9],⟨areaIndex (3,5,7),true,(330117/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[28],⟨areaIndex (2,4,9),false,(18629/62500)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (0,2,5),true,(378673/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[31],⟨areaIndex (3,4,5),false,(33829/125000)⟩⟩, .regular ⟨.polynomial 55,[31],⟨areaIndex (2,3,4),false,(18629/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[411, 11, 450, 22, 447, 10, 424],⟨areaIndex (4,7,8),true,(20423/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[407, 18, 19, 448, 89, 27, 35],⟨areaIndex (1,3,8),true,(44327/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[408, 19, 20, 449, 104, 438, 15],⟨areaIndex (1,7,8),true,(56369/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[409, 20, 21, 450, 453, 51, 7],⟨areaIndex (3,7,8),true,(12969/100000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(12969/100000)⟩, ⟨areaIndex (1,7,8),true,(56369/500000)⟩, ⟨areaIndex (1,3,8),true,(44327/125000)⟩,
   ⟨areaIndex (4,7,8),true,(20423/200000)⟩, ⟨areaIndex (2,3,4),false,(18629/62500)⟩, ⟨areaIndex (3,4,5),false,(33829/125000)⟩,
   ⟨areaIndex (0,2,5),true,(378673/1000000)⟩, ⟨areaIndex (2,4,9),false,(18629/62500)⟩, ⟨areaIndex (3,5,7),true,(330117/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(293599/1000000)⟩, ⟨areaIndex (0,4,5),true,(378673/1000000)⟩, ⟨areaIndex (0,3,5),true,(56247/125000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[410, 21, 22, 451, 33, 427, 28],⟨areaIndex (3,8,9),true,(77601/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[407, 25, 441, 21, 48, 13, 452],⟨areaIndex (0,7,8),true,(71433/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[47, 432, 3, 22, 32, 440, 430],⟨areaIndex (3,4,7),true,(63977/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[405, 429, 22, 5, 405],⟨areaIndex (1,5,8),false,(108511/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[406, 430, 23, 6, 29, 41],⟨areaIndex (2,3,8),true,(69103/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[407, 431, 24, 7, 32, 371],⟨areaIndex (2,5,8),false,(29623/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[372, 14, 439, 21, 10, 11],⟨areaIndex (3,4,7),false,(65299/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[373, 433, 16, 2, 469, 99, 467],⟨areaIndex (0,1,8),true,(160087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[374, 434, 17, 3, 14, 19],⟨areaIndex (0,5,8),true,(92243/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[375, 435, 18, 4, 416, 414],⟨areaIndex (1,2,8),false,(669821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[376, 436, 19, 5, 376],⟨areaIndex (2,3,8),false,(520401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[377, 437, 20, 6, 47, 440],⟨areaIndex (4,5,8),true,(51039/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(51039/500000)⟩, ⟨areaIndex (2,3,8),false,(520401/1000000)⟩, ⟨areaIndex (1,2,8),false,(669821/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(92243/500000)⟩, ⟨areaIndex (0,1,8),true,(160087/1000000)⟩, ⟨areaIndex (3,4,7),false,(65299/250000)⟩,
   ⟨areaIndex (2,5,8),false,(29623/62500)⟩, ⟨areaIndex (2,3,8),true,(69103/250000)⟩, ⟨areaIndex (1,5,8),false,(108511/200000)⟩,
   ⟨areaIndex (3,4,7),true,(63977/500000)⟩, ⟨areaIndex (0,7,8),true,(71433/500000)⟩, ⟨areaIndex (3,8,9),true,(77601/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[6, 30, 442, 445, 18, 24],⟨areaIndex (0,2,7),true,(149799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 31, 443, 446, 49, 27],⟨areaIndex (2,4,7),true,(172603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 32, 444, 447, 450, 42, 13],⟨areaIndex (3,7,9),true,(76947/500000)⟩⟩, .regular ⟨.polynomial 30,[16, 33],⟨areaIndex (1,3,5),true,(727187/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[446, 16],⟨areaIndex (2,3,5),true,(36477/50000)⟩⟩, .regular ⟨.polynomial 32,[447, 20],⟨areaIndex (2,4,5),true,(140393/200000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 16, 448],⟨areaIndex (0,2,8),true,(77133/200000)⟩⟩, .regular ⟨.polynomial 35,[35, 10, 445],⟨areaIndex (0,3,5),true,(450837/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[474, 469, 5],⟨areaIndex (0,3,9),true,(169947/500000)⟩⟩, .regular ⟨.polynomial 38,[41, 461, 7],⟨areaIndex (1,2,4),true,(401043/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[42, 23, 452],⟨areaIndex (1,2,8),true,(170589/500000)⟩⟩, .regular ⟨.polynomial 39,[465, 463, 20],⟨areaIndex (1,3,4),true,(156977/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(156977/500000)⟩, ⟨areaIndex (1,2,8),true,(170589/500000)⟩, ⟨areaIndex (1,2,4),true,(401043/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(169947/500000)⟩, ⟨areaIndex (0,3,5),true,(450837/1000000)⟩, ⟨areaIndex (0,2,8),true,(77133/200000)⟩,
   ⟨areaIndex (2,4,5),true,(140393/200000)⟩, ⟨areaIndex (2,3,5),true,(36477/50000)⟩, ⟨areaIndex (1,3,5),true,(727187/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(76947/500000)⟩, ⟨areaIndex (2,4,7),true,(172603/1000000)⟩, ⟨areaIndex (0,2,7),true,(149799/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 40,[37, 43, 12],⟨areaIndex (1,4,5),true,(60503/125000)⟩⟩, .regular ⟨.polynomial 42,[451, 24, 444],⟨areaIndex (3,5,9),true,(170601/500000)⟩⟩,
   .regular ⟨.polynomial 4,[488, 8, 32, 4, 440],⟨areaIndex (1,2,5),true,(61579/250000)⟩⟩, .regular ⟨.polynomial 56,[33, 457, 8, 460, 21],⟨areaIndex (0,2,7),true,(5999/40000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 464, 473, 466, 35],⟨areaIndex (1,2,3),true,(1013/6250)⟩⟩, .regular ⟨.polynomial 7,[11, 459, 43, 462, 23],⟨areaIndex (2,4,7),true,(172609/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[122, 459, 10, 6, 432],⟨areaIndex (0,3,4),true,(171147/1000000)⟩⟩, .regular ⟨.polynomial 47,[37, 457, 11, 40, 397],⟨areaIndex (0,5,8),true,(36953/200000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 458, 41, 461, 398],⟨areaIndex (4,5,8),true,(319/3125)⟩⟩, .regular ⟨.polynomial 58,[475, 3, 473, 48, 26],⟨areaIndex (1,2,7),true,(67849/500000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 460, 36, 43, 23],⟨areaIndex (1,5,8),true,(130519/500000)⟩⟩, .regular ⟨.polynomial 48,[468, 48, 465, 10, 44, 475, 441],⟨areaIndex (5,7,8),true,(26941/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(26941/250000)⟩, ⟨areaIndex (1,5,8),true,(130519/500000)⟩, ⟨areaIndex (1,2,7),true,(67849/500000)⟩,
   ⟨areaIndex (4,5,8),true,(319/3125)⟩, ⟨areaIndex (0,5,8),true,(36953/200000)⟩, ⟨areaIndex (0,3,4),true,(171147/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(172609/1000000)⟩, ⟨areaIndex (1,2,3),true,(1013/6250)⟩, ⟨areaIndex (0,2,7),true,(5999/40000)⟩,
   ⟨areaIndex (1,2,5),true,(61579/250000)⟩, ⟨areaIndex (3,5,9),true,(170601/500000)⟩, ⟨areaIndex (1,4,5),true,(60503/125000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 13,[19, 37, 462, 2, 45, 478, 25],⟨areaIndex (1,5,7),true,(58691/250000)⟩⟩, .regular ⟨.polynomial 14,[6, 46, 465, 43, 488, 20, 435],⟨areaIndex (0,3,8),true,(86953/500000)⟩⟩,
   .regular ⟨.polynomial 15,[22, 468, 464, 4, 40, 471, 34],⟨areaIndex (2,3,7),true,(208693/1000000)⟩⟩, .regular ⟨.polynomial 16,[497, 465, 490, 22, 20, 468, 450],⟨areaIndex (2,4,8),true,(11117/62500)⟩⟩,
   .regular ⟨.polynomial 17,[132, 7, 24, 491, 500, 468, 451],⟨areaIndex (1,4,8),true,(7593/62500)⟩⟩, .regular ⟨.polynomial 51,[13, 39, 471],⟨areaIndex (0,2,8),true,(385841/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 10, 468],⟨areaIndex (0,3,5),true,(451671/1000000)⟩⟩, .regular ⟨.polynomial 20,[494, 11, 10],⟨areaIndex (0,4,5),true,(75969/200000)⟩⟩,
   .regular ⟨.polynomial 53,[477, 474, 8],⟨areaIndex (2,5,8),true,(73441/250000)⟩⟩, .regular ⟨.polynomial 23,[471, 45, 9],⟨areaIndex (3,5,7),true,(165227/500000)⟩⟩,
   .regular ⟨.polynomial 25,[28],⟨areaIndex (2,4,9),false,(59607/200000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (0,2,5),true,(75969/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(75969/200000)⟩, ⟨areaIndex (2,4,9),false,(59607/200000)⟩, ⟨areaIndex (3,5,7),true,(165227/500000)⟩,
   ⟨areaIndex (2,5,8),true,(73441/250000)⟩, ⟨areaIndex (0,4,5),true,(75969/200000)⟩, ⟨areaIndex (0,3,5),true,(451671/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(385841/1000000)⟩, ⟨areaIndex (1,4,8),true,(7593/62500)⟩, ⟨areaIndex (2,4,8),true,(11117/62500)⟩,
   ⟨areaIndex (2,3,7),true,(208693/1000000)⟩, ⟨areaIndex (0,3,8),true,(86953/500000)⟩, ⟨areaIndex (1,5,7),true,(58691/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 29,[31],⟨areaIndex (3,4,5),false,(13523/50000)⟩⟩, .regular ⟨.polynomial 55,[31],⟨areaIndex (2,3,4),false,(59607/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[465, 11, 504, 22, 501, 10, 478],⟨areaIndex (4,7,8),true,(102131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[461, 18, 19, 502, 143, 27, 35],⟨areaIndex (1,3,8),true,(70937/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[462, 19, 20, 503, 158, 492, 15],⟨areaIndex (1,7,8),true,(112787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[463, 20, 21, 504, 507, 50, 7],⟨areaIndex (3,7,8),true,(16223/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[464, 21, 22, 505, 33, 481, 28],⟨areaIndex (3,8,9),true,(155231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[461, 25, 495, 21, 47, 13, 506],⟨areaIndex (0,7,8),true,(5721/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[46, 486, 3, 22, 32, 494, 484],⟨areaIndex (3,4,7),true,(63979/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[459, 483, 22, 5, 459],⟨areaIndex (1,5,8),false,(271243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[460, 484, 23, 6, 29, 41],⟨areaIndex (2,3,8),true,(69137/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[461, 485, 24, 7, 32, 425],⟨areaIndex (2,5,8),false,(59223/125000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(59223/125000)⟩, ⟨areaIndex (2,3,8),true,(69137/250000)⟩, ⟨areaIndex (1,5,8),false,(271243/500000)⟩,
   ⟨areaIndex (3,4,7),true,(63979/500000)⟩, ⟨areaIndex (0,7,8),true,(5721/40000)⟩, ⟨areaIndex (3,8,9),true,(155231/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(16223/125000)⟩, ⟨areaIndex (1,7,8),true,(112787/1000000)⟩, ⟨areaIndex (1,3,8),true,(70937/200000)⟩,
   ⟨areaIndex (4,7,8),true,(102131/1000000)⟩, ⟨areaIndex (2,3,4),false,(59607/200000)⟩, ⟨areaIndex (3,4,5),false,(13523/50000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[426, 14, 493, 21, 10, 11],⟨areaIndex (3,4,7),false,(261131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[427, 487, 16, 2, 523, 153, 521],⟨areaIndex (0,1,8),true,(1281/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[428, 488, 17, 3, 14, 19],⟨areaIndex (0,5,8),true,(185237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[429, 489, 18, 4, 470, 468],⟨areaIndex (1,2,8),false,(334903/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[430, 490, 19, 5, 35, 466],⟨areaIndex (1,3,8),false,(275661/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[431, 491, 20, 6, 431],⟨areaIndex (2,3,8),false,(130059/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[432, 492, 21, 7, 16, 17],⟨areaIndex (3,4,8),false,(193099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[433, 493, 22, 8, 49, 496],⟨areaIndex (4,5,8),true,(102097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[8, 32, 498, 501, 20, 26],⟨areaIndex (0,2,7),true,(75149/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 33, 499, 502, 51, 29],⟨areaIndex (2,4,7),true,(5397/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 34, 500, 503, 506, 44, 15],⟨areaIndex (3,7,9),true,(30787/200000)⟩⟩, .regular ⟨.polynomial 30,[18, 35],⟨areaIndex (1,3,5),true,(727401/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(727401/1000000)⟩, ⟨areaIndex (3,7,9),true,(30787/200000)⟩, ⟨areaIndex (2,4,7),true,(5397/31250)⟩,
   ⟨areaIndex (0,2,7),true,(75149/500000)⟩, ⟨areaIndex (4,5,8),true,(102097/1000000)⟩, ⟨areaIndex (3,4,8),false,(193099/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(130059/250000)⟩, ⟨areaIndex (1,3,8),false,(275661/500000)⟩, ⟨areaIndex (1,2,8),false,(334903/500000)⟩,
   ⟨areaIndex (0,5,8),true,(185237/1000000)⟩, ⟨areaIndex (0,1,8),true,(1281/8000)⟩, ⟨areaIndex (3,4,7),false,(261131/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 31,[502, 18],⟨areaIndex (2,3,5),true,(364817/500000)⟩⟩, .regular ⟨.polynomial 32,[503, 22],⟨areaIndex (2,4,5),true,(701981/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 18, 504],⟨areaIndex (0,2,8),true,(386323/1000000)⟩⟩, .regular ⟨.polynomial 35,[37, 12, 501],⟨areaIndex (0,3,5),true,(452143/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[530, 525, 5],⟨areaIndex (0,3,9),true,(67987/200000)⟩⟩, .regular ⟨.polynomial 38,[43, 517, 7],⟨areaIndex (1,2,4),true,(200701/500000)⟩⟩,
   .regular ⟨.polynomial 59,[44, 25, 508],⟨areaIndex (1,2,8),true,(68297/200000)⟩⟩, .regular ⟨.polynomial 39,[521, 519, 22],⟨areaIndex (1,3,4),true,(156979/500000)⟩⟩,
   .regular ⟨.polynomial 40,[39, 45, 12],⟨areaIndex (1,4,5),true,(484623/1000000)⟩⟩, .regular ⟨.polynomial 42,[507, 26, 500],⟨areaIndex (3,5,9),true,(341231/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[544, 8, 34, 4, 496],⟨areaIndex (1,2,5),true,(49401/200000)⟩⟩, .regular ⟨.polynomial 56,[35, 513, 8, 516, 23],⟨areaIndex (0,2,7),true,(18799/125000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(18799/125000)⟩, ⟨areaIndex (1,2,5),true,(49401/200000)⟩, ⟨areaIndex (3,5,9),true,(341231/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(484623/1000000)⟩, ⟨areaIndex (1,3,4),true,(156979/500000)⟩, ⟨areaIndex (1,2,8),true,(68297/200000)⟩,
   ⟨areaIndex (1,2,4),true,(200701/500000)⟩, ⟨areaIndex (0,3,9),true,(67987/200000)⟩, ⟨areaIndex (0,3,5),true,(452143/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(386323/1000000)⟩, ⟨areaIndex (2,4,5),true,(701981/1000000)⟩, ⟨areaIndex (2,3,5),true,(364817/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 45,[6, 520, 529, 522, 37],⟨areaIndex (1,2,3),true,(5069/31250)⟩⟩, .regular ⟨.polynomial 7,[11, 515, 45, 518, 25],⟨areaIndex (2,4,7),true,(43177/250000)⟩⟩,
   .regular ⟨.polynomial 46,[178, 515, 10, 6, 488],⟨areaIndex (0,3,4),true,(171563/1000000)⟩⟩, .regular ⟨.polynomial 47,[39, 513, 11, 42, 453],⟨areaIndex (0,5,8),true,(18539/100000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 514, 43, 517, 454],⟨areaIndex (4,5,8),true,(102099/1000000)⟩⟩, .regular ⟨.polynomial 58,[531, 3, 529, 50, 28],⟨areaIndex (1,2,7),true,(135833/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 516, 38, 45, 24],⟨areaIndex (1,5,8),true,(261327/1000000)⟩⟩, .regular ⟨.polynomial 48,[524, 50, 521, 10, 46, 531, 497],⟨areaIndex (5,7,8),true,(53931/500000)⟩⟩,
   .regular ⟨.polynomial 13,[19, 39, 518, 2, 47, 534, 26],⟨areaIndex (1,5,7),true,(234981/1000000)⟩⟩, .regular ⟨.polynomial 14,[6, 48, 521, 45, 544, 20, 491],⟨areaIndex (0,3,8),true,(174211/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[22, 524, 520, 4, 42, 527, 36],⟨areaIndex (2,3,7),true,(208791/1000000)⟩⟩, .regular ⟨.polynomial 16,[553, 521, 546, 22, 20, 524, 506],⟨areaIndex (2,4,8),true,(177951/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(177951/1000000)⟩, ⟨areaIndex (2,3,7),true,(208791/1000000)⟩, ⟨areaIndex (0,3,8),true,(174211/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(234981/1000000)⟩, ⟨areaIndex (5,7,8),true,(53931/500000)⟩, ⟨areaIndex (1,5,8),true,(261327/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(135833/1000000)⟩, ⟨areaIndex (4,5,8),true,(102099/1000000)⟩, ⟨areaIndex (0,5,8),true,(18539/100000)⟩,
   ⟨areaIndex (0,3,4),true,(171563/1000000)⟩, ⟨areaIndex (2,4,7),true,(43177/250000)⟩, ⟨areaIndex (1,2,3),true,(5069/31250)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 17,[188, 7, 24, 547, 556, 524, 507],⟨areaIndex (1,4,8),true,(60759/500000)⟩⟩, .regular ⟨.polynomial 51,[13, 41, 527],⟨areaIndex (0,2,8),true,(386417/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 10, 524],⟨areaIndex (0,3,5),true,(452601/1000000)⟩⟩, .regular ⟨.polynomial 20,[550, 11, 10],⟨areaIndex (0,4,5),true,(380489/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[35, 3, 33],⟨areaIndex (1,3,4),false,(622903/1000000)⟩⟩, .regular ⟨.polynomial 53,[534, 531, 9],⟨areaIndex (2,5,8),true,(146931/500000)⟩⟩,
   .regular ⟨.polynomial 23,[528, 48, 10],⟨areaIndex (3,5,7),true,(165323/500000)⟩⟩, .regular ⟨.polynomial 25,[29],⟨areaIndex (2,4,9),false,(298019/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[4],⟨areaIndex (0,2,5),true,(380489/1000000)⟩⟩, .regular ⟨.polynomial 29,[32],⟨areaIndex (3,4,5),false,(135183/500000)⟩⟩,
   .regular ⟨.polynomial 55,[32],⟨areaIndex (2,3,4),false,(298019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[522, 12, 561, 23, 558, 11, 535],⟨areaIndex (4,7,8),true,(5107/50000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(5107/50000)⟩, ⟨areaIndex (2,3,4),false,(298019/1000000)⟩, ⟨areaIndex (3,4,5),false,(135183/500000)⟩,
   ⟨areaIndex (0,2,5),true,(380489/1000000)⟩, ⟨areaIndex (2,4,9),false,(298019/1000000)⟩, ⟨areaIndex (3,5,7),true,(165323/500000)⟩,
   ⟨areaIndex (2,5,8),true,(146931/500000)⟩, ⟨areaIndex (1,3,4),false,(622903/1000000)⟩, ⟨areaIndex (0,4,5),true,(380489/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(452601/1000000)⟩, ⟨areaIndex (0,2,8),true,(386417/1000000)⟩, ⟨areaIndex (1,4,8),true,(60759/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[518, 19, 20, 559, 200, 28, 36],⟨areaIndex (1,3,8),true,(354723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[519, 20, 21, 560, 215, 549, 16],⟨areaIndex (1,7,8),true,(112813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[520, 21, 22, 561, 564, 53, 7],⟨areaIndex (3,7,8),true,(32459/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[521, 22, 23, 562, 34, 538, 29],⟨areaIndex (3,8,9),true,(77623/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[518, 26, 552, 22, 50, 14, 563],⟨areaIndex (0,7,8),true,(143111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[49, 543, 3, 23, 33, 551, 541],⟨areaIndex (3,4,7),true,(127961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[13, 0, 554, 556, 574, 15, 14],⟨areaIndex (0,5,7),true,(189611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[517, 541, 24, 6, 517],⟨areaIndex (1,5,8),false,(33903/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[518, 542, 25, 7, 31, 43],⟨areaIndex (2,3,8),true,(138311/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[519, 543, 26, 8, 34, 483],⟨areaIndex (2,5,8),false,(94737/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[484, 15, 551, 23, 11, 12],⟨areaIndex (3,4,7),false,(32637/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[485, 545, 17, 2, 581, 211, 579],⟨areaIndex (0,1,8),true,(160147/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(160147/1000000)⟩, ⟨areaIndex (3,4,7),false,(32637/125000)⟩, ⟨areaIndex (2,5,8),false,(94737/200000)⟩,
   ⟨areaIndex (2,3,8),true,(138311/500000)⟩, ⟨areaIndex (1,5,8),false,(33903/62500)⟩, ⟨areaIndex (0,5,7),true,(189611/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(127961/1000000)⟩, ⟨areaIndex (0,7,8),true,(143111/1000000)⟩, ⟨areaIndex (3,8,9),true,(77623/500000)⟩,
   ⟨areaIndex (3,7,8),true,(32459/250000)⟩, ⟨areaIndex (1,7,8),true,(112813/1000000)⟩, ⟨areaIndex (1,3,8),true,(354723/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[486, 546, 18, 3, 15, 21],⟨areaIndex (0,5,8),true,(185653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[487, 547, 19, 4, 528, 526],⟨areaIndex (1,2,8),false,(334899/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[488, 548, 20, 5, 37, 524],⟨areaIndex (1,3,8),false,(275601/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[489, 549, 21, 6, 489],⟨areaIndex (2,3,8),false,(260069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[490, 550, 22, 7, 17, 18],⟨areaIndex (3,4,8),false,(19303/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[491, 551, 23, 8, 51, 554],⟨areaIndex (4,5,8),true,(102109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[8, 34, 556, 559, 21, 28],⟨areaIndex (0,2,7),true,(18821/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 35, 557, 560, 53, 31],⟨areaIndex (2,4,7),true,(172759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 36, 558, 561, 564, 46, 16],⟨areaIndex (3,7,9),true,(38489/250000)⟩⟩, .regular ⟨.polynomial 30,[19, 37],⟨areaIndex (1,3,5),true,(29101/40000)⟩⟩,
   .regular ⟨.polynomial 31,[560, 19],⟨areaIndex (2,3,5),true,(364843/500000)⟩⟩, .regular ⟨.polynomial 32,[561, 23],⟨areaIndex (2,4,5),true,(70199/100000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(70199/100000)⟩, ⟨areaIndex (2,3,5),true,(364843/500000)⟩, ⟨areaIndex (1,3,5),true,(29101/40000)⟩,
   ⟨areaIndex (3,7,9),true,(38489/250000)⟩, ⟨areaIndex (2,4,7),true,(172759/1000000)⟩, ⟨areaIndex (0,2,7),true,(18821/125000)⟩,
   ⟨areaIndex (4,5,8),true,(102109/1000000)⟩, ⟨areaIndex (3,4,8),false,(19303/100000)⟩, ⟨areaIndex (2,3,8),false,(260069/500000)⟩,
   ⟨areaIndex (1,3,8),false,(275601/500000)⟩, ⟨areaIndex (1,2,8),false,(334899/500000)⟩, ⟨areaIndex (0,5,8),true,(185653/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 34,[5, 19, 562],⟨areaIndex (0,2,8),true,(386679/1000000)⟩⟩, .regular ⟨.polynomial 35,[39, 12, 559],⟨areaIndex (0,3,5),true,(7076/15625)⟩⟩,
   .regular ⟨.polynomial 36,[588, 583, 5],⟨areaIndex (0,3,9),true,(84989/250000)⟩⟩, .regular ⟨.polynomial 37,[20, 584, 555],⟨areaIndex (0,5,9),true,(375611/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[46, 576, 8],⟨areaIndex (1,2,4),true,(50199/125000)⟩⟩, .regular ⟨.polynomial 59,[47, 27, 567],⟨areaIndex (1,2,8),true,(170823/500000)⟩⟩,
   .regular ⟨.polynomial 39,[580, 578, 24],⟨areaIndex (1,3,4),true,(313961/1000000)⟩⟩, .regular ⟨.polynomial 40,[42, 48, 13],⟨areaIndex (1,4,5),true,(242477/500000)⟩⟩,
   .regular ⟨.polynomial 42,[566, 28, 559],⟨areaIndex (3,5,9),true,(170623/500000)⟩⟩, .regular ⟨.polynomial 43,[15, 33, 49],⟨areaIndex (4,5,7),true,(312111/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[604, 10, 37, 5, 556],⟨areaIndex (1,2,5),true,(123691/500000)⟩⟩, .regular ⟨.polynomial 56,[38, 573, 10, 576, 25],⟨areaIndex (0,2,7),true,(7531/50000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(7531/50000)⟩, ⟨areaIndex (1,2,5),true,(123691/500000)⟩, ⟨areaIndex (4,5,7),true,(312111/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(170623/500000)⟩, ⟨areaIndex (1,4,5),true,(242477/500000)⟩, ⟨areaIndex (1,3,4),true,(313961/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(170823/500000)⟩, ⟨areaIndex (1,2,4),true,(50199/125000)⟩, ⟨areaIndex (0,5,9),true,(375611/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(84989/250000)⟩, ⟨areaIndex (0,3,5),true,(7076/15625)⟩, ⟨areaIndex (0,2,8),true,(386679/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 45,[7, 580, 589, 582, 40],⟨areaIndex (1,2,3),true,(40569/250000)⟩⟩, .regular ⟨.polynomial 7,[13, 575, 49, 578, 27],⟨areaIndex (2,4,7),true,(172761/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[238, 575, 12, 7, 548],⟨areaIndex (0,3,4),true,(171793/1000000)⟩⟩, .regular ⟨.polynomial 62,[2, 574, 8, 583, 40],⟨areaIndex (1,3,9),true,(74307/500000)⟩⟩,
   .regular ⟨.polynomial 47,[43, 574, 14, 46, 514],⟨areaIndex (0,5,8),true,(92869/500000)⟩⟩, .regular ⟨.polynomial 10,[17, 575, 47, 578, 515],⟨areaIndex (4,5,8),true,(10211/100000)⟩⟩,
   .regular ⟨.polynomial 58,[592, 4, 590, 55, 31],⟨areaIndex (1,2,7),true,(27181/200000)⟩⟩, .regular ⟨.polynomial 60,[13, 577, 42, 49, 27],⟨areaIndex (1,5,8),true,(261493/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[585, 55, 582, 12, 50, 592, 558],⟨areaIndex (5,7,8),true,(107917/1000000)⟩⟩, .regular ⟨.polynomial 13,[22, 43, 579, 2, 51, 595, 29],⟨areaIndex (1,5,7),true,(235103/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 52, 582, 49, 605, 23, 552],⟨areaIndex (0,3,8),true,(8719/50000)⟩⟩, .regular ⟨.polynomial 15,[25, 585, 581, 4, 46, 588, 39],⟨areaIndex (2,3,7),true,(104423/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(104423/500000)⟩, ⟨areaIndex (0,3,8),true,(8719/50000)⟩, ⟨areaIndex (1,5,7),true,(235103/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(107917/1000000)⟩, ⟨areaIndex (1,5,8),true,(261493/1000000)⟩, ⟨areaIndex (1,2,7),true,(27181/200000)⟩,
   ⟨areaIndex (4,5,8),true,(10211/100000)⟩, ⟨areaIndex (0,5,8),true,(92869/500000)⟩, ⟨areaIndex (1,3,9),true,(74307/500000)⟩,
   ⟨areaIndex (0,3,4),true,(171793/1000000)⟩, ⟨areaIndex (2,4,7),true,(172761/1000000)⟩, ⟨areaIndex (1,2,3),true,(40569/250000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 16,[614, 582, 607, 25, 23, 585, 567],⟨areaIndex (2,4,8),true,(88997/500000)⟩⟩, .regular ⟨.polynomial 49,[249, 15, 23, 597, 617, 43, 559],⟨areaIndex (0,4,7),true,(74597/500000)⟩⟩,
   .regular ⟨.polynomial 17,[250, 8, 28, 609, 618, 586, 569],⟨areaIndex (1,4,8),true,(60767/500000)⟩⟩, .regular ⟨.polynomial 50,[18, 610, 23, 587, 24, 9, 570],⟨areaIndex (4,8,9),true,(115187/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[16, 47, 590],⟨areaIndex (0,2,8),true,(386731/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 12, 587],⟨areaIndex (0,3,5),true,(226559/500000)⟩⟩,
   .regular ⟨.polynomial 20,[613, 13, 12],⟨areaIndex (0,4,5),true,(23803/62500)⟩⟩, .regular ⟨.polynomial 21,[12, 603, 17],⟨areaIndex (1,2,4),true,(200833/500000)⟩⟩,
   .regular ⟨.polynomial 61,[41, 5, 39],⟨areaIndex (1,3,4),false,(311349/500000)⟩⟩, .regular ⟨.polynomial 63,[6, 13, 15],⟨areaIndex (1,4,5),true,(485137/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[599, 596, 13],⟨areaIndex (2,5,8),true,(293917/1000000)⟩⟩, .regular ⟨.polynomial 23,[593, 56, 14],⟨areaIndex (3,5,7),true,(330753/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(330753/1000000)⟩, ⟨areaIndex (2,5,8),true,(293917/1000000)⟩, ⟨areaIndex (1,4,5),true,(485137/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(311349/500000)⟩, ⟨areaIndex (1,2,4),true,(200833/500000)⟩, ⟨areaIndex (0,4,5),true,(23803/62500)⟩,
   ⟨areaIndex (0,3,5),true,(226559/500000)⟩, ⟨areaIndex (0,2,8),true,(386731/1000000)⟩, ⟨areaIndex (4,8,9),true,(115187/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(60767/500000)⟩, ⟨areaIndex (0,4,7),true,(74597/500000)⟩, ⟨areaIndex (2,4,8),true,(88997/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 54,[18, 60, 15],⟨areaIndex (4,5,7),true,(312167/1000000)⟩⟩, .regular ⟨.polynomial 24,[19, 9, 588],⟨areaIndex (4,5,9),true,(310297/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[31],⟨areaIndex (0,1,4),false,(686039/1000000)⟩⟩, .regular ⟨.polynomial 28,[8],⟨areaIndex (0,2,5),true,(23803/62500)⟩⟩,
   .regular ⟨.polynomial 29,[41],⟨areaIndex (3,4,5),false,(135157/500000)⟩⟩, .regular ⟨.polynomial 55,[41],⟨areaIndex (2,3,4),false,(29801/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[589, 18, 628, 30, 625, 17, 602],⟨areaIndex (4,7,8),true,(1596/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[585, 25, 26, 626, 267, 36, 45],⟨areaIndex (1,3,8),true,(70949/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[586, 26, 27, 627, 282, 616, 22],⟨areaIndex (1,7,8),true,(28207/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[587, 27, 28, 628, 631, 63, 9],⟨areaIndex (3,7,8),true,(25973/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[584, 32, 618, 27, 58, 17, 629],⟨areaIndex (0,7,8),true,(71579/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,1,2, true⟩,[57, 609, 2, 28, 57],⟨areaIndex (1,2,7),false,(46397/100000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,2,7),false,(46397/100000)⟩, ⟨areaIndex (0,7,8),true,(71579/500000)⟩, ⟨areaIndex (3,7,8),true,(25973/200000)⟩,
   ⟨areaIndex (1,7,8),true,(28207/250000)⟩, ⟨areaIndex (1,3,8),true,(70949/200000)⟩, ⟨areaIndex (4,7,8),true,(1596/15625)⟩,
   ⟨areaIndex (2,3,4),false,(29801/100000)⟩, ⟨areaIndex (3,4,5),false,(135157/500000)⟩, ⟨areaIndex (0,2,5),true,(23803/62500)⟩,
   ⟨areaIndex (0,1,4),false,(686039/1000000)⟩, ⟨areaIndex (4,5,9),true,(310297/1000000)⟩, ⟨areaIndex (4,5,7),true,(312167/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[58, 610, 3, 29, 41, 618, 608],⟨areaIndex (3,4,7),true,(63981/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[583, 13, 27, 623, 583],⟨areaIndex (1,5,7),false,(283209/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,0,2, true⟩,[584, 608, 30, 6, 644, 597, 595],⟨areaIndex (0,2,8),false,(2971/4000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[585, 609, 31, 7, 585],⟨areaIndex (1,5,8),false,(271213/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[586, 610, 32, 8, 39, 53],⟨areaIndex (2,3,8),true,(276663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[587, 611, 33, 9, 42, 551],⟨areaIndex (2,5,8),false,(473629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,4,5, true⟩,[588, 612, 34, 10, 587, 13],⟨areaIndex (4,5,8),false,(40431/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[553, 19, 620, 31, 625, 585],⟨areaIndex (2,4,7),false,(11439/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[554, 20, 621, 32, 14, 15],⟨areaIndex (3,4,7),false,(261077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[555, 615, 22, 4, 651, 281, 649],⟨areaIndex (0,1,8),true,(1001/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[556, 616, 23, 5, 18, 28],⟨areaIndex (0,5,8),true,(37177/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[557, 617, 24, 6, 46, 593],⟨areaIndex (1,3,8),false,(110227/200000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(110227/200000)⟩, ⟨areaIndex (0,5,8),true,(37177/200000)⟩, ⟨areaIndex (0,1,8),true,(1001/6250)⟩,
   ⟨areaIndex (3,4,7),false,(261077/1000000)⟩, ⟨areaIndex (2,4,7),false,(11439/25000)⟩, ⟨areaIndex (4,5,8),false,(40431/100000)⟩,
   ⟨areaIndex (2,5,8),false,(473629/1000000)⟩, ⟨areaIndex (2,3,8),true,(276663/1000000)⟩, ⟨areaIndex (1,5,8),false,(271213/500000)⟩,
   ⟨areaIndex (0,2,8),false,(2971/4000)⟩, ⟨areaIndex (1,5,7),false,(283209/500000)⟩, ⟨areaIndex (3,4,7),true,(63981/500000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[558, 618, 25, 7, 28, 53, 593],⟨areaIndex (1,4,8),false,(18129/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,7, true⟩,[559, 619, 26, 8, 42, 635, 11],⟨areaIndex (1,7,8),false,(140359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[560, 620, 27, 9, 560],⟨areaIndex (2,3,8),false,(520083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[561, 621, 28, 10, 633, 593],⟨areaIndex (2,4,8),false,(46713/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[562, 622, 29, 11, 64, 625],⟨areaIndex (4,5,8),true,(25529/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[11, 44, 627, 630, 25, 36],⟨areaIndex (0,2,7),true,(75359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,8, false⟩,[12, 45, 628, 631, 15, 7],⟨areaIndex (0,7,8),false,(103641/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[13, 46, 629, 632, 67, 42],⟨areaIndex (2,4,7),true,(17279/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[14, 47, 630, 633, 5, 626],⟨areaIndex (3,7,8),false,(297579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[15, 48, 631, 634, 599, 14],⟨areaIndex (4,5,7),false,(15369/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,8, true⟩,[16, 49, 632, 635, 6, 5],⟨areaIndex (4,7,8),false,(16477/62500)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(16477/62500)⟩, ⟨areaIndex (4,5,7),false,(15369/25000)⟩, ⟨areaIndex (3,7,8),false,(297579/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(17279/100000)⟩, ⟨areaIndex (0,7,8),false,(103641/250000)⟩, ⟨areaIndex (0,2,7),true,(75359/500000)⟩,
   ⟨areaIndex (4,5,8),true,(25529/250000)⟩, ⟨areaIndex (2,4,8),false,(46713/100000)⟩, ⟨areaIndex (2,3,8),false,(520083/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(140359/500000)⟩, ⟨areaIndex (1,4,8),false,(18129/50000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(1201/4000)⟩, ⟨areaIndex (0,1,4),false,(686039/1000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(457/4000)⟩, ⟨areaIndex (0,1,7),false,(16948485487/40000000000)⟩,
   ⟨areaIndex (0,1,8),true,(1001/6250)⟩, ⟨areaIndex (0,2,4),true,(11363/20000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(23803/62500)⟩, ⟨areaIndex (0,2,7),true,(75359/500000)⟩, ⟨areaIndex (0,2,8),true,(386731/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(171793/1000000)⟩, ⟨areaIndex (0,3,5),true,(226559/500000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(23803/62500)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,4,7),true,(74597/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(71579/500000)⟩,
   ⟨areaIndex (0,7,8),false,(103641/250000)⟩, ⟨areaIndex (1,2,3),true,(40569/250000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,5),true,(123691/500000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,7),true,(27181/200000)⟩, ⟨areaIndex (1,2,7),false,(46397/100000)⟩, ⟨areaIndex (1,3,4),true,(313961/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(311349/500000)⟩, ⟨areaIndex (1,3,5),true,(29101/40000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(70949/200000)⟩, ⟨areaIndex (1,3,8),false,(110227/200000)⟩,
   ⟨areaIndex (1,3,9),true,(74307/500000)⟩, ⟨areaIndex (1,4,5),true,(485137/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(60767/500000)⟩, ⟨areaIndex (1,4,8),false,(18129/50000)⟩, ⟨areaIndex (1,5,8),false,(271213/500000)⟩,
   ⟨areaIndex (1,5,9),false,(47711935779/50000000000)⟩, ⟨areaIndex (1,7,8),true,(28207/250000)⟩, ⟨areaIndex (1,7,8),false,(140359/500000)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (2,3,5),true,(364843/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(104423/500000)⟩, ⟨areaIndex (2,3,8),true,(276663/1000000)⟩, ⟨areaIndex (2,3,8),false,(520083/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(70199/100000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(17279/100000)⟩, ⟨areaIndex (2,4,7),false,(11439/25000)⟩, ⟨areaIndex (2,4,8),true,(88997/500000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(293917/1000000)⟩, ⟨areaIndex (2,5,9),true,(7457/25000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(2807/25000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(135157/500000)⟩, ⟨areaIndex (3,4,7),true,(63981/500000)⟩, ⟨areaIndex (3,4,7),false,(261077/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(170623/500000)⟩,
   ⟨areaIndex (3,7,8),true,(25973/200000)⟩, ⟨areaIndex (3,7,8),false,(297579/1000000)⟩, ⟨areaIndex (4,5,7),true,(312167/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(15369/25000)⟩, ⟨areaIndex (4,5,8),true,(25529/250000)⟩, ⟨areaIndex (4,5,8),false,(40431/100000)⟩,
   ⟨areaIndex (4,5,9),true,(310297/1000000)⟩, ⟨areaIndex (4,7,8),true,(1596/15625)⟩, ⟨areaIndex (4,7,8),false,(16477/62500)⟩,
   ⟨areaIndex (5,7,8),true,(107917/1000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  have hb3 := replay_sound hs hx hr hb2 steps2_checked
  have hb4 := replay_sound hs hx hr hb3 steps3_checked
  have hb5 := replay_sound hs hx hr hb4 steps4_checked
  have hb6 := replay_sound hs hx hr hb5 steps5_checked
  have hb7 := replay_sound hs hx hr hb6 steps6_checked
  have hb8 := replay_sound hs hx hr hb7 steps7_checked
  have hb9 := replay_sound hs hx hr hb8 steps8_checked
  have hb10 := replay_sound hs hx hr hb9 steps9_checked
  have hb11 := replay_sound hs hx hr hb10 steps10_checked
  have hb12 := replay_sound hs hx hr hb11 steps11_checked
  have hb13 := replay_sound hs hx hr hb12 steps12_checked
  have hb14 := replay_sound hs hx hr hb13 steps13_checked
  have hb15 := replay_sound hs hx hr hb14 steps14_checked
  have hb16 := replay_sound hs hx hr hb15 steps15_checked
  have hb17 := replay_sound hs hx hr hb16 steps16_checked
  have hb18 := replay_sound hs hx hr hb17 steps17_checked
  have hb19 := replay_sound hs hx hr hb18 steps18_checked
  have hb20 := replay_sound hs hx hr hb19 steps19_checked
  have hb21 := replay_sound hs hx hr hb20 steps20_checked
  have hb22 := replay_sound hs hx hr hb21 steps21_checked
  have hb23 := replay_sound hs hx hr hb22 steps22_checked
  have hb24 := replay_sound hs hx hr hb23 steps23_checked
  have hb25 := replay_sound hs hx hr hb24 steps24_checked
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hsub : exported.all (state49.contains) = true := by decide +kernel
  intro e he
  exact hb50 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppmmpmStage1
