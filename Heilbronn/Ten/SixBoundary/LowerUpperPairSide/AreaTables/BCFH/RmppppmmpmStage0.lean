module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmppppmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppmmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(136721/250000)), ((21139/200000),(479911/1000000)), ((11363/20000),(881577/1000000)), ((26211/50000),(907/1000)), ((11363/20000),(881577/1000000)), ((572979/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((297131/1000000),(708787/1000000)), ((212863/1000000),(622081/1000000)), ((211197/1000000),(663091/1000000)), ((95629/200000),(887363/1000000)), ((181939/250000),(1)), ((119863/1000000),(582699/1000000))]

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
  [⟨areaIndex (2,5,9),false,(15258208737/20000000000)⟩, ⟨areaIndex (2,5,8),false,(657090921657/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(18943241/20000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(6518768399/10000000000)⟩,
   ⟨areaIndex (1,2,8),false,(344244489583/500000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,8,9),false,(307/400)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,8),false,(756090424033/1000000000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(216088495733/250000000000)⟩,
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
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (15258208737/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60]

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
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 42, 27],⟨areaIndex (1,5,8),false,(618171/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 34, 28],⟨areaIndex (2,3,8),false,(575163/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 35, 27],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 3,[66, 56, 64, 62, 21],⟨areaIndex (0,2,5),true,(56309/500000)⟩⟩,
   .regular ⟨.polynomial 4,[67, 40, 0, 53, 20],⟨areaIndex (1,2,5),true,(108853/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 42, 51, 43, 5],⟨areaIndex (1,2,3),true,(97869/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 38, 43, 42, 9],⟨areaIndex (2,4,9),true,(4121/40000)⟩⟩, .regular ⟨.polynomial 7,[43, 38, 42, 41, 8],⟨areaIndex (2,4,7),true,(55693/500000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 35, 50, 46, 12],⟨areaIndex (2,3,8),true,(10237/50000)⟩⟩, .regular ⟨.polynomial 9,[4, 36, 53, 42, 12],⟨areaIndex (1,5,8),true,(43023/200000)⟩⟩,
   .regular ⟨.polynomial 10,[46, 37, 43, 40, 13],⟨areaIndex (4,5,8),true,(5971/62500)⟩⟩, .regular ⟨.polynomial 11,[68, 0, 63, 44, 8],⟨areaIndex (0,5,8),true,(4129/40000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(4129/40000)⟩, ⟨areaIndex (4,5,8),true,(5971/62500)⟩, ⟨areaIndex (1,5,8),true,(43023/200000)⟩,
   ⟨areaIndex (2,3,8),true,(10237/50000)⟩, ⟨areaIndex (2,4,7),true,(55693/500000)⟩, ⟨areaIndex (2,4,9),true,(4121/40000)⟩,
   ⟨areaIndex (1,2,3),true,(97869/1000000)⟩, ⟨areaIndex (1,2,5),true,(108853/1000000)⟩, ⟨areaIndex (0,2,5),true,(56309/500000)⟩,
   ⟨areaIndex (2,4,8),false,(509577/1000000)⟩, ⟨areaIndex (2,3,8),false,(575163/1000000)⟩, ⟨areaIndex (1,5,8),false,(618171/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[39, 75, 45, 74, 3, 73, 15],⟨areaIndex (0,1,8),true,(111417/1000000)⟩⟩, .regular ⟨.polynomial 13,[51, 53, 40, 61, 46, 56, 11],⟨areaIndex (1,5,7),true,(34473/200000)⟩⟩,
   .regular ⟨.polynomial 14,[70, 47, 43, 10, 66, 52, 16],⟨areaIndex (0,3,8),true,(128021/1000000)⟩⟩, .regular ⟨.polynomial 15,[59, 46, 42, 63, 57, 49, 14],⟨areaIndex (2,3,7),true,(160373/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[75, 43, 68, 54, 73, 46, 29],⟨areaIndex (2,4,8),true,(81423/500000)⟩⟩, .regular ⟨.polynomial 17,[79, 6, 61, 69, 78, 46, 30],⟨areaIndex (1,4,8),true,(113443/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[57, 40, 48, 49, 56, 42, 20],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩, .regular ⟨.polynomial 19,[4, 7, 46],⟨areaIndex (0,3,5),true,(162123/500000)⟩⟩,
   .regular ⟨.polynomial 20,[72, 8, 9],⟨areaIndex (0,4,5),true,(291761/1000000)⟩⟩, .regular ⟨.polynomial 21,[69, 62, 13],⟨areaIndex (1,2,4),true,(148693/500000)⟩⟩,
   .regular ⟨.polynomial 22,[24, 5, 11],⟨areaIndex (2,5,8),false,(124639/200000)⟩⟩, .regular ⟨.polynomial 23,[50, 4, 45],⟨areaIndex (3,5,7),true,(56303/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(56303/200000)⟩, ⟨areaIndex (2,5,8),false,(124639/200000)⟩, ⟨areaIndex (1,2,4),true,(148693/500000)⟩,
   ⟨areaIndex (0,4,5),true,(291761/1000000)⟩, ⟨areaIndex (0,3,5),true,(162123/500000)⟩, ⟨areaIndex (3,7,8),true,(19103/200000)⟩,
   ⟨areaIndex (1,4,8),true,(113443/1000000)⟩, ⟨areaIndex (2,4,8),true,(81423/500000)⟩, ⟨areaIndex (2,3,7),true,(160373/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(128021/1000000)⟩, ⟨areaIndex (1,5,7),true,(34473/200000)⟩, ⟨areaIndex (0,1,8),true,(111417/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[13, 47, 44],⟨areaIndex (4,5,9),true,(4399/15625)⟩⟩, .regular ⟨.polynomial 25,[61],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .support 26 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [73, 3] ⟨areaIndex (1,2,5),true,(109037/1000000)⟩, .support 27 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [5, 32] ⟨areaIndex (1,2,3),true,(21577/200000)⟩,
   .regular ⟨.polynomial 28,[7],⟨areaIndex (0,2,5),true,(291761/1000000)⟩⟩, .regular ⟨.polynomial 29,[59],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[47, 14, 85, 88, 82, 13, 59],⟨areaIndex (4,7,8),true,(20103/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[45, 62, 82, 89, 87, 70, 60],⟨areaIndex (3,4,7),true,(25343/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[44, 21, 20, 84, 94, 77, 76],⟨areaIndex (1,3,8),true,(328741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[45, 22, 21, 85, 93, 74, 19],⟨areaIndex (1,7,8),true,(6407/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[46, 23, 22, 86, 89, 2, 10],⟨areaIndex (3,7,8),true,(116709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[47, 24, 23, 87, 89, 63, 61],⟨areaIndex (3,8,9),true,(27639/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(27639/200000)⟩, ⟨areaIndex (3,7,8),true,(116709/1000000)⟩, ⟨areaIndex (1,7,8),true,(6407/62500)⟩,
   ⟨areaIndex (1,3,8),true,(328741/1000000)⟩, ⟨areaIndex (3,4,7),true,(25343/250000)⟩, ⟨areaIndex (4,7,8),true,(20103/200000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(291761/1000000)⟩, ⟨areaIndex (1,2,3),true,(21577/200000)⟩,
   ⟨areaIndex (1,2,5),true,(109037/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (4,5,9),true,(4399/15625)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[46, 55, 86, 87, 99, 83, 82],⟨areaIndex (1,2,7),true,(57769/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[45, 29, 78, 0, 24, 94, 89],⟨areaIndex (0,7,8),true,(58969/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[44, 69, 4, 1, 83, 77, 67],⟨areaIndex (3,4,7),true,(121909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[44, 0, 80, 82, 100, 19, 18],⟨areaIndex (0,5,7),true,(77173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[44, 16, 26, 83, 86, 77, 72],⟨areaIndex (2,7,9),true,(110469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,2, true⟩,[45, 68, 31, 8, 104, 58, 56],⟨areaIndex (0,2,8),false,(46567/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[46, 69, 32, 9, 46],⟨areaIndex (1,5,8),false,(56843/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[47, 70, 33, 10, 15, 81],⟨areaIndex (2,3,8),true,(7517/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[48, 71, 34, 11, 17, 14],⟨areaIndex (2,5,8),false,(510443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[15, 21, 79, 29, 108, 107, 106],⟨areaIndex (0,1,7),true,(112071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[16, 73, 79, 2, 109, 108, 107],⟨areaIndex (0,1,8),true,(75107/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[17, 74, 80, 3, 18, 27],⟨areaIndex (0,5,8),true,(16207/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(16207/125000)⟩, ⟨areaIndex (0,1,8),true,(75107/500000)⟩, ⟨areaIndex (0,1,7),true,(112071/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(510443/1000000)⟩, ⟨areaIndex (2,3,8),true,(7517/31250)⟩, ⟨areaIndex (1,5,8),false,(56843/100000)⟩,
   ⟨areaIndex (0,2,8),false,(46567/62500)⟩, ⟨areaIndex (2,7,9),true,(110469/1000000)⟩, ⟨areaIndex (0,5,7),true,(77173/500000)⟩,
   ⟨areaIndex (3,4,7),true,(121909/1000000)⟩, ⟨areaIndex (0,7,8),true,(58969/500000)⟩, ⟨areaIndex (1,2,7),true,(57769/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[18, 75, 81, 4, 57, 55],⟨areaIndex (1,2,8),false,(671139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[19, 76, 82, 5, 22, 93],⟨areaIndex (1,5,8),true,(224659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[20, 77, 83, 6, 20],⟨areaIndex (2,3,8),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[21, 78, 84, 7, 87, 81],⟨areaIndex (4,5,8),true,(99767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[7, 74, 83, 86, 23, 109],⟨areaIndex (0,2,7),true,(103989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 75, 84, 87, 89, 36],⟨areaIndex (2,4,7),true,(9757/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 76, 85, 88, 91, 80, 18],⟨areaIndex (3,7,9),true,(67561/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[10, 77, 86, 89, 48, 30, 78],⟨areaIndex (4,7,9),true,(16147/125000)⟩⟩,
   .regular ⟨.polynomial 30,[22, 78],⟨areaIndex (1,3,5),true,(351181/500000)⟩⟩, .regular ⟨.polynomial 31,[88, 22],⟨areaIndex (2,3,5),true,(716559/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[89, 27],⟨areaIndex (2,4,5),true,(140073/200000)⟩⟩, .regular ⟨.polynomial 33,[13, 114, 102],⟨areaIndex (0,1,3),true,(298071/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(298071/1000000)⟩, ⟨areaIndex (2,4,5),true,(140073/200000)⟩, ⟨areaIndex (2,3,5),true,(716559/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(351181/500000)⟩, ⟨areaIndex (4,7,9),true,(16147/125000)⟩, ⟨areaIndex (3,7,9),true,(67561/500000)⟩,
   ⟨areaIndex (2,4,7),true,(9757/62500)⟩, ⟨areaIndex (0,2,7),true,(103989/1000000)⟩, ⟨areaIndex (4,5,8),true,(99767/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (1,5,8),true,(224659/1000000)⟩, ⟨areaIndex (1,2,8),false,(671139/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[7, 22, 91],⟨areaIndex (0,2,8),true,(314927/1000000)⟩⟩, .regular ⟨.polynomial 35,[46, 13, 88],⟨areaIndex (0,3,5),true,(350677/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[117, 112, 7],⟨areaIndex (0,3,9),true,(160561/500000)⟩⟩, .regular ⟨.polynomial 37,[23, 113, 84],⟨areaIndex (0,5,9),true,(170173/500000)⟩⟩,
   .regular ⟨.polynomial 38,[27, 105, 10],⟨areaIndex (1,2,4),true,(7293/20000)⟩⟩, .regular ⟨.polynomial 39,[108, 106, 26],⟨areaIndex (1,3,4),true,(307909/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[48, 16, 14],⟨areaIndex (1,4,5),true,(437869/1000000)⟩⟩, .regular ⟨.polynomial 41,[101, 26, 88],⟨areaIndex (2,5,9),true,(296469/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[95, 32, 88],⟨areaIndex (3,5,9),true,(64839/200000)⟩⟩, .regular ⟨.polynomial 43,[17, 38, 91],⟨areaIndex (4,5,7),true,(146641/500000)⟩⟩,
   .regular ⟨.polynomial 4,[133, 11, 41, 5, 86],⟨areaIndex (1,2,5),true,(38913/200000)⟩⟩, .regular ⟨.polynomial 44,[130, 105, 42, 17, 73],⟨areaIndex (0,2,7),true,(111601/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(111601/1000000)⟩, ⟨areaIndex (1,2,5),true,(38913/200000)⟩, ⟨areaIndex (4,5,7),true,(146641/500000)⟩,
   ⟨areaIndex (3,5,9),true,(64839/200000)⟩, ⟨areaIndex (2,5,9),true,(296469/1000000)⟩, ⟨areaIndex (1,4,5),true,(437869/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(307909/1000000)⟩, ⟨areaIndex (1,2,4),true,(7293/20000)⟩, ⟨areaIndex (0,5,9),true,(170173/500000)⟩,
   ⟨areaIndex (0,3,9),true,(160561/500000)⟩, ⟨areaIndex (0,3,5),true,(350677/1000000)⟩, ⟨areaIndex (0,2,8),true,(314927/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[7, 109, 118, 111, 46],⟨areaIndex (1,2,3),true,(2294/15625)⟩⟩, .regular ⟨.polynomial 6,[112, 5, 110, 14, 43],⟨areaIndex (2,4,9),true,(110521/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[15, 105, 57, 108, 29],⟨areaIndex (2,4,7),true,(19659/125000)⟩⟩, .regular ⟨.polynomial 46,[15, 105, 13, 9, 79],⟨areaIndex (0,3,4),true,(34261/250000)⟩⟩,
   .regular ⟨.polynomial 47,[47, 103, 14, 109, 46],⟨areaIndex (0,5,8),true,(68893/500000)⟩⟩, .regular ⟨.polynomial 9,[6, 104, 20, 110, 47],⟨areaIndex (1,5,8),true,(236001/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[19, 105, 111, 108, 48],⟨areaIndex (4,5,8),true,(5021/50000)⟩⟩, .regular ⟨.polynomial 48,[113, 61, 110, 12, 112, 120, 87],⟨areaIndex (5,7,8),true,(24881/250000)⟩⟩,
   .regular ⟨.polynomial 13,[22, 46, 107, 43, 113, 123, 29],⟨areaIndex (1,5,7),true,(205883/1000000)⟩⟩, .regular ⟨.polynomial 14,[5, 114, 110, 52, 133, 23, 83],⟨areaIndex (0,3,8),true,(149741/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[25, 113, 109, 45, 49, 116, 39],⟨areaIndex (2,3,7),true,(469/2500)⟩⟩, .regular ⟨.polynomial 16,[142, 110, 135, 25, 22, 113, 96],⟨areaIndex (2,4,8),true,(84513/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(84513/500000)⟩, ⟨areaIndex (2,3,7),true,(469/2500)⟩, ⟨areaIndex (0,3,8),true,(149741/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(205883/1000000)⟩, ⟨areaIndex (5,7,8),true,(24881/250000)⟩, ⟨areaIndex (4,5,8),true,(5021/50000)⟩,
   ⟨areaIndex (1,5,8),true,(236001/1000000)⟩, ⟨areaIndex (0,5,8),true,(68893/500000)⟩, ⟨areaIndex (0,3,4),true,(34261/250000)⟩,
   ⟨areaIndex (2,4,7),true,(19659/125000)⟩, ⟨areaIndex (2,4,9),true,(110521/1000000)⟩, ⟨areaIndex (1,2,3),true,(2294/15625)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 49,[24, 14, 22, 125, 145, 45, 88],⟨areaIndex (0,4,7),true,(132673/1000000)⟩⟩, .regular ⟨.polynomial 17,[25, 6, 28, 137, 146, 114, 98],⟨areaIndex (1,4,8),true,(2361/20000)⟩⟩,
   .regular ⟨.polynomial 50,[17, 138, 22, 115, 23, 7, 99],⟨areaIndex (4,8,9),true,(106857/1000000)⟩⟩, .regular ⟨.polynomial 51,[15, 49, 118],⟨areaIndex (0,2,8),true,(322539/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 11, 115],⟨areaIndex (0,3,5),true,(380527/1000000)⟩⟩, .regular ⟨.polynomial 20,[141, 12, 10],⟨areaIndex (0,4,5),true,(165603/500000)⟩⟩,
   .regular ⟨.polynomial 52,[5, 140, 34],⟨areaIndex (0,4,9),true,(354849/1000000)⟩⟩, .regular ⟨.polynomial 21,[54, 132, 16],⟨areaIndex (1,2,4),true,(36581/100000)⟩⟩,
   .regular ⟨.polynomial 53,[126, 123, 12],⟨areaIndex (2,5,8),true,(71381/250000)⟩⟩, .regular ⟨.polynomial 23,[120, 58, 13],⟨areaIndex (3,5,7),true,(309233/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[15, 63, 14],⟨areaIndex (4,5,7),true,(300459/1000000)⟩⟩, .regular ⟨.polynomial 25,[36],⟨areaIndex (2,4,9),false,(59927/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(59927/200000)⟩, ⟨areaIndex (4,5,7),true,(300459/1000000)⟩, ⟨areaIndex (3,5,7),true,(309233/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(71381/250000)⟩, ⟨areaIndex (1,2,4),true,(36581/100000)⟩, ⟨areaIndex (0,4,9),true,(354849/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(165603/500000)⟩, ⟨areaIndex (0,3,5),true,(380527/1000000)⟩, ⟨areaIndex (0,2,8),true,(322539/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(106857/1000000)⟩, ⟨areaIndex (1,4,8),true,(2361/20000)⟩, ⟨areaIndex (0,4,7),true,(132673/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 28,[6],⟨areaIndex (0,2,5),true,(165603/500000)⟩⟩, .regular ⟨.polynomial 29,[39],⟨areaIndex (3,4,5),false,(283441/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[39],⟨areaIndex (2,3,4),false,(59927/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[116, 16, 154, 27, 151, 15, 128],⟨areaIndex (4,7,8),true,(5059/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[58, 131, 62, 28, 9, 26, 13],⟨areaIndex (4,7,9),true,(138391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[113, 22, 24, 153, 41, 35, 44],⟨areaIndex (1,3,8),true,(87069/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[114, 23, 25, 154, 56, 143, 21],⟨areaIndex (1,7,8),true,(54499/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[115, 24, 26, 155, 158, 64, 9],⟨areaIndex (3,7,8),true,(124051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[116, 25, 27, 156, 41, 132, 35],⟨areaIndex (3,8,9),true,(30047/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[116, 4, 155, 20, 168, 13, 151],⟨areaIndex (1,2,7),true,(60913/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[114, 31, 147, 0, 59, 18, 158],⟨areaIndex (0,7,8),true,(13211/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[58, 138, 4, 1, 41, 146, 136],⟨areaIndex (3,4,7),true,(31727/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(31727/250000)⟩, ⟨areaIndex (0,7,8),true,(13211/100000)⟩, ⟨areaIndex (1,2,7),true,(60913/500000)⟩,
   ⟨areaIndex (3,8,9),true,(30047/200000)⟩, ⟨areaIndex (3,7,8),true,(124051/1000000)⟩, ⟨areaIndex (1,7,8),true,(54499/500000)⟩,
   ⟨areaIndex (1,3,8),true,(87069/250000)⟩, ⟨areaIndex (4,7,9),true,(138391/1000000)⟩, ⟨areaIndex (4,7,8),true,(5059/50000)⟩,
   ⟨areaIndex (2,3,4),false,(59927/200000)⟩, ⟨areaIndex (3,4,5),false,(283441/1000000)⟩, ⟨areaIndex (0,2,5),true,(165603/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[112, 135, 30, 6, 112],⟨areaIndex (1,5,8),false,(109779/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[113, 136, 31, 7, 36, 51],⟨areaIndex (2,3,8),true,(265827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[114, 137, 32, 8, 39, 80],⟨areaIndex (2,5,8),false,(121129/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[81, 17, 145, 28, 174, 51, 172],⟨areaIndex (0,1,7),true,(114027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[82, 139, 19, 2, 175, 52, 173],⟨areaIndex (0,1,8),true,(39389/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[83, 140, 20, 3, 16, 24],⟨areaIndex (0,5,8),true,(123/800)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[84, 141, 21, 4, 123, 121],⟨areaIndex (1,2,8),false,(13411/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[85, 142, 22, 5, 44, 58],⟨areaIndex (1,5,8),true,(241053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[86, 143, 23, 6, 86],⟨areaIndex (2,3,8),false,(132119/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[87, 144, 24, 7, 58, 147],⟨areaIndex (4,5,8),true,(3159/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[120, 23, 152, 43, 19, 20],⟨areaIndex (3,4,7),false,(265137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[8, 39, 150, 153, 22, 31],⟨areaIndex (0,2,7),true,(62741/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(62741/500000)⟩, ⟨areaIndex (3,4,7),false,(265137/1000000)⟩, ⟨areaIndex (4,5,8),true,(3159/31250)⟩,
   ⟨areaIndex (2,3,8),false,(132119/250000)⟩, ⟨areaIndex (1,5,8),true,(241053/1000000)⟩, ⟨areaIndex (1,2,8),false,(13411/20000)⟩,
   ⟨areaIndex (0,5,8),true,(123/800)⟩, ⟨areaIndex (0,1,8),true,(39389/250000)⟩, ⟨areaIndex (0,1,7),true,(114027/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(121129/250000)⟩, ⟨areaIndex (2,3,8),true,(265827/1000000)⟩, ⟨areaIndex (1,5,8),false,(109779/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 40, 151, 154, 61, 36],⟨areaIndex (2,4,7),true,(83437/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 41, 152, 155, 158, 52, 16],⟨areaIndex (3,7,9),true,(74181/500000)⟩⟩,
   .regular ⟨.polynomial 30,[19, 42],⟨areaIndex (1,3,5),true,(178843/250000)⟩⟩, .regular ⟨.polynomial 31,[154, 19],⟨areaIndex (2,3,5),true,(723901/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[155, 24],⟨areaIndex (2,4,5),true,(70103/100000)⟩⟩, .regular ⟨.polynomial 33,[13, 180, 168],⟨areaIndex (0,1,3),true,(300027/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 19, 157],⟨areaIndex (0,2,8),true,(5478/15625)⟩⟩, .regular ⟨.polynomial 35,[45, 13, 154],⟨areaIndex (0,3,5),true,(396491/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[183, 178, 6],⟨areaIndex (0,3,9),true,(167181/500000)⟩⟩, .regular ⟨.polynomial 38,[23, 170, 8],⟨areaIndex (1,2,4),true,(3817/10000)⟩⟩,
   .regular ⟨.polynomial 39,[173, 171, 22],⟨areaIndex (1,3,4),true,(78227/250000)⟩⟩, .regular ⟨.polynomial 40,[45, 15, 13],⟨areaIndex (1,4,5),true,(460191/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(460191/1000000)⟩, ⟨areaIndex (1,3,4),true,(78227/250000)⟩, ⟨areaIndex (1,2,4),true,(3817/10000)⟩,
   ⟨areaIndex (0,3,9),true,(167181/500000)⟩, ⟨areaIndex (0,3,5),true,(396491/1000000)⟩, ⟨areaIndex (0,2,8),true,(5478/15625)⟩,
   ⟨areaIndex (0,1,3),true,(300027/1000000)⟩, ⟨areaIndex (2,4,5),true,(70103/100000)⟩, ⟨areaIndex (2,3,5),true,(723901/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(178843/250000)⟩, ⟨areaIndex (3,7,9),true,(74181/500000)⟩, ⟨areaIndex (2,4,7),true,(83437/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 42,[159, 27, 152],⟨areaIndex (3,5,9),true,(67247/200000)⟩⟩, .regular ⟨.polynomial 4,[196, 8, 36, 3, 149],⟨areaIndex (1,2,5),true,(217357/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[37, 165, 7, 168, 23],⟨areaIndex (0,2,7),true,(130867/1000000)⟩⟩, .regular ⟨.polynomial 45,[5, 172, 181, 174, 39],⟨areaIndex (1,2,3),true,(77613/500000)⟩⟩,
   .regular ⟨.polynomial 57,[12, 167, 26, 170, 25],⟨areaIndex (2,3,7),true,(47493/250000)⟩⟩, .regular ⟨.polynomial 7,[12, 168, 53, 171, 26],⟨areaIndex (2,4,7),true,(83501/500000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 168, 10, 7, 142],⟨areaIndex (0,3,4),true,(38369/250000)⟩⟩, .regular ⟨.polynomial 47,[42, 166, 11, 46, 109],⟨areaIndex (0,5,8),true,(19847/125000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 167, 17, 47, 110],⟨areaIndex (1,5,8),true,(123743/500000)⟩⟩, .regular ⟨.polynomial 10,[16, 168, 48, 171, 111],⟨areaIndex (4,5,8),true,(101157/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[185, 4, 183, 5, 23],⟨areaIndex (1,2,7),true,(31303/250000)⟩⟩, .regular ⟨.polynomial 48,[177, 57, 174, 11, 50, 184, 151],⟨areaIndex (5,7,8),true,(103533/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(103533/1000000)⟩, ⟨areaIndex (1,2,7),true,(31303/250000)⟩, ⟨areaIndex (4,5,8),true,(101157/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(123743/500000)⟩, ⟨areaIndex (0,5,8),true,(19847/125000)⟩, ⟨areaIndex (0,3,4),true,(38369/250000)⟩,
   ⟨areaIndex (2,4,7),true,(83501/500000)⟩, ⟨areaIndex (2,3,7),true,(47493/250000)⟩, ⟨areaIndex (1,2,3),true,(77613/500000)⟩,
   ⟨areaIndex (0,2,7),true,(130867/1000000)⟩, ⟨areaIndex (1,2,5),true,(217357/1000000)⟩, ⟨areaIndex (3,5,9),true,(67247/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 13,[20, 41, 171, 1, 51, 187, 27],⟨areaIndex (1,5,7),true,(13849/62500)⟩⟩, .regular ⟨.polynomial 14,[6, 52, 174, 48, 197, 21, 147],⟨areaIndex (0,3,8),true,(161013/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[23, 177, 173, 3, 44, 180, 37],⟨areaIndex (2,3,7),true,(20143/100000)⟩⟩, .regular ⟨.polynomial 16,[206, 174, 199, 23, 20, 177, 160],⟨areaIndex (2,4,8),true,(17357/100000)⟩⟩,
   .regular ⟨.polynomial 17,[22, 6, 25, 200, 209, 177, 161],⟨areaIndex (1,4,8),true,(1199/10000)⟩⟩, .regular ⟨.polynomial 51,[14, 42, 180],⟨areaIndex (0,2,8),true,(355977/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 10, 177],⟨areaIndex (0,3,5),true,(412789/1000000)⟩⟩, .regular ⟨.polynomial 20,[203, 11, 9],⟨areaIndex (0,4,5),true,(352933/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[186, 183, 8],⟨areaIndex (2,5,8),true,(289533/1000000)⟩⟩, .regular ⟨.polynomial 23,[180, 49, 9],⟨areaIndex (3,5,7),true,(40073/125000)⟩⟩,
   .regular ⟨.polynomial 54,[12, 54, 10],⟨areaIndex (4,5,7),true,(30587/100000)⟩⟩, .regular ⟨.polynomial 25,[30],⟨areaIndex (2,4,9),false,(29897/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(29897/100000)⟩, ⟨areaIndex (4,5,7),true,(30587/100000)⟩, ⟨areaIndex (3,5,7),true,(40073/125000)⟩,
   ⟨areaIndex (2,5,8),true,(289533/1000000)⟩, ⟨areaIndex (0,4,5),true,(352933/1000000)⟩, ⟨areaIndex (0,3,5),true,(412789/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(355977/1000000)⟩, ⟨areaIndex (1,4,8),true,(1199/10000)⟩, ⟨areaIndex (2,4,8),true,(17357/100000)⟩,
   ⟨areaIndex (2,3,7),true,(20143/100000)⟩, ⟨areaIndex (0,3,8),true,(161013/1000000)⟩, ⟨areaIndex (1,5,7),true,(13849/62500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 28,[4],⟨areaIndex (0,2,5),true,(352933/1000000)⟩⟩, .regular ⟨.polynomial 29,[33],⟨areaIndex (3,4,5),false,(276099/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[33],⟨areaIndex (2,3,4),false,(29897/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[176, 12, 214, 24, 211, 11, 188],⟨areaIndex (4,7,8),true,(25417/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[172, 18, 20, 212, 34, 29, 37],⟨areaIndex (1,3,8),true,(70489/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[173, 19, 21, 213, 49, 202, 16],⟨areaIndex (1,7,8),true,(111153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[174, 20, 22, 214, 217, 54, 8],⟨areaIndex (3,7,8),true,(7951/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[175, 21, 23, 215, 34, 191, 30],⟨areaIndex (3,8,9),true,(7681/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[172, 26, 205, 21, 51, 14, 216],⟨areaIndex (0,7,8),true,(8651/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[50, 196, 3, 22, 34, 204, 194],⟨areaIndex (3,4,7),true,(127713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[170, 193, 25, 5, 170],⟨areaIndex (1,5,8),false,(272363/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[171, 194, 26, 6, 31, 43],⟨areaIndex (2,3,8),true,(272247/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(272247/1000000)⟩, ⟨areaIndex (1,5,8),false,(272363/500000)⟩, ⟨areaIndex (3,4,7),true,(127713/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(8651/62500)⟩, ⟨areaIndex (3,8,9),true,(7681/50000)⟩, ⟨areaIndex (3,7,8),true,(7951/62500)⟩,
   ⟨areaIndex (1,7,8),true,(111153/1000000)⟩, ⟨areaIndex (1,3,8),true,(70489/200000)⟩, ⟨areaIndex (4,7,8),true,(25417/250000)⟩,
   ⟨areaIndex (2,3,4),false,(29897/100000)⟩, ⟨areaIndex (3,4,5),false,(276099/1000000)⟩, ⟨areaIndex (0,2,5),true,(352933/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[172, 195, 27, 7, 34, 138],⟨areaIndex (2,5,8),false,(119639/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[139, 15, 203, 22, 232, 43, 230],⟨areaIndex (0,1,7),true,(114227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[140, 197, 17, 2, 233, 44, 231],⟨areaIndex (0,1,8),true,(159087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[141, 198, 18, 3, 14, 20],⟨areaIndex (0,5,8),true,(83979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[142, 199, 19, 4, 181, 179],⟨areaIndex (1,2,8),false,(167547/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[143, 200, 20, 5, 39, 50],⟨areaIndex (1,5,8),true,(31331/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[144, 201, 21, 6, 144],⟨areaIndex (2,3,8),false,(524467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[145, 202, 22, 7, 50, 205],⟨areaIndex (4,5,8),true,(1587/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[178, 21, 210, 38, 17, 18],⟨areaIndex (3,4,7),false,(263099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[8, 33, 208, 211, 20, 27],⟨areaIndex (0,2,7),true,(27553/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 34, 209, 212, 53, 30],⟨areaIndex (2,4,7),true,(33993/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 35, 210, 213, 216, 46, 15],⟨areaIndex (3,7,9),true,(152049/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(152049/1000000)⟩, ⟨areaIndex (2,4,7),true,(33993/200000)⟩, ⟨areaIndex (0,2,7),true,(27553/200000)⟩,
   ⟨areaIndex (3,4,7),false,(263099/1000000)⟩, ⟨areaIndex (4,5,8),true,(1587/15625)⟩, ⟨areaIndex (2,3,8),false,(524467/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(31331/125000)⟩, ⟨areaIndex (1,2,8),false,(167547/250000)⟩, ⟨areaIndex (0,5,8),true,(83979/500000)⟩,
   ⟨areaIndex (0,1,8),true,(159087/1000000)⟩, ⟨areaIndex (0,1,7),true,(114227/1000000)⟩, ⟨areaIndex (2,5,8),false,(119639/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 30,[18, 36],⟨areaIndex (1,3,5),true,(11274/15625)⟩⟩, .regular ⟨.polynomial 31,[212, 18],⟨areaIndex (2,3,5),true,(363533/500000)⟩⟩,
   .regular ⟨.polynomial 32,[213, 22],⟨areaIndex (2,4,5),true,(350759/500000)⟩⟩, .regular ⟨.polynomial 33,[13, 238, 226],⟨areaIndex (0,1,3),true,(300227/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 19, 215],⟨areaIndex (0,2,8),true,(369181/1000000)⟩⟩, .regular ⟨.polynomial 35,[39, 13, 212],⟨areaIndex (0,3,5),true,(421971/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[241, 236, 6],⟨areaIndex (0,3,9),true,(338049/1000000)⟩⟩, .regular ⟨.polynomial 38,[44, 228, 8],⟨areaIndex (1,2,4),true,(388177/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[231, 229, 22],⟨areaIndex (1,3,4),true,(313713/1000000)⟩⟩, .regular ⟨.polynomial 40,[40, 15, 13],⟨areaIndex (1,4,5),true,(118029/250000)⟩⟩,
   .regular ⟨.polynomial 42,[217, 26, 210],⟨areaIndex (3,5,9),true,(16981/50000)⟩⟩, .regular ⟨.polynomial 4,[254, 8, 34, 3, 207],⟨areaIndex (1,2,5),true,(7169/31250)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(7169/31250)⟩, ⟨areaIndex (3,5,9),true,(16981/50000)⟩, ⟨areaIndex (1,4,5),true,(118029/250000)⟩,
   ⟨areaIndex (1,3,4),true,(313713/1000000)⟩, ⟨areaIndex (1,2,4),true,(388177/1000000)⟩, ⟨areaIndex (0,3,9),true,(338049/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(421971/1000000)⟩, ⟨areaIndex (0,2,8),true,(369181/1000000)⟩, ⟨areaIndex (0,1,3),true,(300227/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(350759/500000)⟩, ⟨areaIndex (2,3,5),true,(363533/500000)⟩, ⟨areaIndex (1,3,5),true,(11274/15625)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 56,[35, 223, 7, 226, 23],⟨areaIndex (0,2,7),true,(140331/1000000)⟩⟩, .regular ⟨.polynomial 45,[5, 230, 239, 232, 37],⟨areaIndex (1,2,3),true,(157587/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[11, 225, 46, 228, 25],⟨areaIndex (2,4,7),true,(170059/1000000)⟩⟩, .regular ⟨.polynomial 46,[11, 225, 9, 6, 199],⟨areaIndex (0,3,4),true,(16189/100000)⟩⟩,
   .regular ⟨.polynomial 47,[39, 223, 10, 43, 166],⟨areaIndex (0,5,8),true,(17089/100000)⟩⟩, .regular ⟨.polynomial 9,[5, 224, 16, 44, 167],⟨areaIndex (1,5,8),true,(253851/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 225, 45, 228, 168],⟨areaIndex (4,5,8),true,(50809/500000)⟩⟩, .regular ⟨.polynomial 58,[242, 4, 240, 52, 22],⟨areaIndex (1,2,7),true,(131313/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[234, 51, 231, 10, 47, 241, 208],⟨areaIndex (5,7,8),true,(21133/200000)⟩⟩, .regular ⟨.polynomial 13,[19, 39, 228, 1, 48, 244, 26],⟨areaIndex (1,5,7),true,(57179/250000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 49, 231, 45, 254, 20, 204],⟨areaIndex (0,3,8),true,(167101/1000000)⟩⟩, .regular ⟨.polynomial 15,[22, 234, 230, 3, 42, 237, 36],⟨areaIndex (2,3,7),true,(205777/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(205777/1000000)⟩, ⟨areaIndex (0,3,8),true,(167101/1000000)⟩, ⟨areaIndex (1,5,7),true,(57179/250000)⟩,
   ⟨areaIndex (5,7,8),true,(21133/200000)⟩, ⟨areaIndex (1,2,7),true,(131313/1000000)⟩, ⟨areaIndex (4,5,8),true,(50809/500000)⟩,
   ⟨areaIndex (1,5,8),true,(253851/1000000)⟩, ⟨areaIndex (0,5,8),true,(17089/100000)⟩, ⟨areaIndex (0,3,4),true,(16189/100000)⟩,
   ⟨areaIndex (2,4,7),true,(170059/1000000)⟩, ⟨areaIndex (1,2,3),true,(157587/1000000)⟩, ⟨areaIndex (0,2,7),true,(140331/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 16,[263, 231, 256, 22, 19, 234, 217],⟨areaIndex (2,4,8),true,(175869/1000000)⟩⟩, .regular ⟨.polynomial 17,[21, 6, 24, 257, 266, 234, 218],⟨areaIndex (1,4,8),true,(120731/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 41, 237],⟨areaIndex (0,2,8),true,(371747/1000000)⟩⟩, .regular ⟨.polynomial 19,[4, 10, 234],⟨areaIndex (0,3,5),true,(430991/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[260, 11, 9],⟨areaIndex (0,4,5),true,(91377/250000)⟩⟩, .regular ⟨.polynomial 53,[243, 240, 8],⟨areaIndex (2,5,8),true,(58333/200000)⟩⟩,
   .regular ⟨.polynomial 23,[237, 47, 9],⟨areaIndex (3,5,7),true,(325881/1000000)⟩⟩, .regular ⟨.polynomial 54,[12, 51, 10],⟨areaIndex (4,5,7),true,(308951/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[29],⟨areaIndex (2,4,9),false,(149241/500000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (0,2,5),true,(91377/250000)⟩⟩,
   .regular ⟨.polynomial 29,[32],⟨areaIndex (3,4,5),false,(136467/500000)⟩⟩, .regular ⟨.polynomial 55,[32],⟨areaIndex (2,3,4),false,(149241/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(149241/500000)⟩, ⟨areaIndex (3,4,5),false,(136467/500000)⟩, ⟨areaIndex (0,2,5),true,(91377/250000)⟩,
   ⟨areaIndex (2,4,9),false,(149241/500000)⟩, ⟨areaIndex (4,5,7),true,(308951/1000000)⟩, ⟨areaIndex (3,5,7),true,(325881/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(58333/200000)⟩, ⟨areaIndex (0,4,5),true,(91377/250000)⟩, ⟨areaIndex (0,3,5),true,(430991/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(371747/1000000)⟩, ⟨areaIndex (1,4,8),true,(120731/1000000)⟩, ⟨areaIndex (2,4,8),true,(175869/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[233, 12, 271, 23, 268, 11, 245],⟨areaIndex (4,7,8),true,(25479/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[229, 18, 20, 269, 33, 28, 36],⟨areaIndex (1,3,8),true,(70739/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[230, 19, 21, 270, 48, 259, 16],⟨areaIndex (1,7,8),true,(56023/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[231, 20, 22, 271, 274, 53, 8],⟨areaIndex (3,7,8),true,(64279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[232, 21, 23, 272, 33, 248, 29],⟨areaIndex (3,8,9),true,(38663/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[229, 26, 262, 21, 50, 14, 273],⟨areaIndex (0,7,8),true,(4403/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[49, 253, 3, 22, 33, 261, 251],⟨areaIndex (3,4,7),true,(63939/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[227, 250, 25, 5, 227],⟨areaIndex (1,5,8),false,(135869/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[228, 251, 26, 6, 30, 42],⟨areaIndex (2,3,8),true,(274513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[229, 252, 27, 7, 33, 195],⟨areaIndex (2,5,8),false,(476279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[196, 15, 260, 22, 289, 42, 287],⟨areaIndex (0,1,7),true,(14281/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[197, 254, 17, 2, 290, 43, 288],⟨areaIndex (0,1,8),true,(79819/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(79819/500000)⟩, ⟨areaIndex (0,1,7),true,(14281/125000)⟩, ⟨areaIndex (2,5,8),false,(476279/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(274513/1000000)⟩, ⟨areaIndex (1,5,8),false,(135869/250000)⟩, ⟨areaIndex (3,4,7),true,(63939/500000)⟩,
   ⟨areaIndex (0,7,8),true,(4403/31250)⟩, ⟨areaIndex (3,8,9),true,(38663/250000)⟩, ⟨areaIndex (3,7,8),true,(64279/500000)⟩,
   ⟨areaIndex (1,7,8),true,(56023/500000)⟩, ⟨areaIndex (1,3,8),true,(70739/200000)⟩, ⟨areaIndex (4,7,8),true,(25479/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[198, 255, 18, 3, 14, 20],⟨areaIndex (0,5,8),true,(176071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[199, 256, 19, 4, 238, 236],⟨areaIndex (1,2,8),false,(167499/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[200, 257, 20, 5, 38, 49],⟨areaIndex (1,5,8),true,(255547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[201, 258, 21, 6, 201],⟨areaIndex (2,3,8),false,(104467/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[202, 259, 22, 7, 49, 262],⟨areaIndex (4,5,8),true,(25459/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[235, 21, 267, 38, 17, 18],⟨areaIndex (3,4,7),false,(262067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[8, 33, 265, 268, 20, 27],⟨areaIndex (0,2,7),true,(143959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 34, 266, 269, 52, 30],⟨areaIndex (2,4,7),true,(171321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 35, 267, 270, 273, 45, 15],⟨areaIndex (3,7,9),true,(76597/500000)⟩⟩, .regular ⟨.polynomial 30,[18, 36],⟨areaIndex (1,3,5),true,(724561/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[269, 18],⟨areaIndex (2,3,5),true,(91051/125000)⟩⟩, .regular ⟨.polynomial 32,[270, 22],⟨areaIndex (2,4,5),true,(350883/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(350883/500000)⟩, ⟨areaIndex (2,3,5),true,(91051/125000)⟩, ⟨areaIndex (1,3,5),true,(724561/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(76597/500000)⟩, ⟨areaIndex (2,4,7),true,(171321/1000000)⟩, ⟨areaIndex (0,2,7),true,(143959/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(262067/1000000)⟩, ⟨areaIndex (4,5,8),true,(25459/250000)⟩, ⟨areaIndex (2,3,8),false,(104467/200000)⟩,
   ⟨areaIndex (1,5,8),true,(255547/1000000)⟩, ⟨areaIndex (1,2,8),false,(167499/250000)⟩, ⟨areaIndex (0,5,8),true,(176071/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 33,[13, 295, 283],⟨areaIndex (0,1,3),true,(37531/125000)⟩⟩, .regular ⟨.polynomial 34,[6, 19, 272],⟨areaIndex (0,2,8),true,(75571/200000)⟩⟩,
   .regular ⟨.polynomial 35,[39, 13, 269],⟨areaIndex (0,3,5),true,(109043/250000)⟩⟩, .regular ⟨.polynomial 36,[298, 293, 6],⟨areaIndex (0,3,9),true,(169597/500000)⟩⟩,
   .regular ⟨.polynomial 38,[44, 285, 8],⟨areaIndex (1,2,4),true,(197817/500000)⟩⟩, .regular ⟨.polynomial 39,[288, 286, 22],⟨areaIndex (1,3,4),true,(156939/500000)⟩⟩,
   .regular ⟨.polynomial 40,[40, 15, 13],⟨areaIndex (1,4,5),true,(239057/500000)⟩⟩, .regular ⟨.polynomial 42,[274, 26, 267],⟨areaIndex (3,5,9),true,(85163/250000)⟩⟩,
   .regular ⟨.polynomial 4,[311, 8, 34, 3, 264],⟨areaIndex (1,2,5),true,(238063/1000000)⟩⟩, .regular ⟨.polynomial 56,[35, 280, 7, 283, 23],⟨areaIndex (0,2,7),true,(145151/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 287, 296, 289, 37],⟨areaIndex (1,2,3),true,(20021/125000)⟩⟩, .regular ⟨.polynomial 7,[11, 282, 46, 285, 25],⟨areaIndex (2,4,7),true,(17137/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(17137/100000)⟩, ⟨areaIndex (1,2,3),true,(20021/125000)⟩, ⟨areaIndex (0,2,7),true,(145151/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(238063/1000000)⟩, ⟨areaIndex (3,5,9),true,(85163/250000)⟩, ⟨areaIndex (1,4,5),true,(239057/500000)⟩,
   ⟨areaIndex (1,3,4),true,(156939/500000)⟩, ⟨areaIndex (1,2,4),true,(197817/500000)⟩, ⟨areaIndex (0,3,9),true,(169597/500000)⟩,
   ⟨areaIndex (0,3,5),true,(109043/250000)⟩, ⟨areaIndex (0,2,8),true,(75571/200000)⟩, ⟨areaIndex (0,1,3),true,(37531/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 46,[11, 282, 9, 6, 256],⟨areaIndex (0,3,4),true,(2601/15625)⟩⟩, .regular ⟨.polynomial 47,[39, 280, 10, 43, 223],⟨areaIndex (0,5,8),true,(177737/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[5, 281, 16, 44, 224],⟨areaIndex (1,5,8),true,(257407/1000000)⟩⟩, .regular ⟨.polynomial 10,[15, 282, 45, 285, 225],⟨areaIndex (4,5,8),true,(50931/500000)⟩⟩,
   .regular ⟨.polynomial 58,[299, 4, 297, 52, 22],⟨areaIndex (1,2,7),true,(66919/500000)⟩⟩, .regular ⟨.polynomial 48,[291, 51, 288, 10, 47, 298, 265],⟨areaIndex (5,7,8),true,(106739/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[19, 39, 285, 1, 48, 301, 26],⟨areaIndex (1,5,7),true,(23201/100000)⟩⟩, .regular ⟨.polynomial 14,[6, 49, 288, 45, 311, 20, 261],⟨areaIndex (0,3,8),true,(170473/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[22, 291, 287, 3, 42, 294, 36],⟨areaIndex (2,3,7),true,(103707/500000)⟩⟩, .regular ⟨.polynomial 16,[320, 288, 313, 22, 19, 291, 274],⟨areaIndex (2,4,8),true,(176927/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[21, 6, 24, 314, 323, 291, 275],⟨areaIndex (1,4,8),true,(7571/62500)⟩⟩, .regular ⟨.polynomial 51,[13, 41, 294],⟨areaIndex (0,2,8),true,(379047/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(379047/1000000)⟩, ⟨areaIndex (1,4,8),true,(7571/62500)⟩, ⟨areaIndex (2,4,8),true,(176927/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(103707/500000)⟩, ⟨areaIndex (0,3,8),true,(170473/1000000)⟩, ⟨areaIndex (1,5,7),true,(23201/100000)⟩,
   ⟨areaIndex (5,7,8),true,(106739/1000000)⟩, ⟨areaIndex (1,2,7),true,(66919/500000)⟩, ⟨areaIndex (4,5,8),true,(50931/500000)⟩,
   ⟨areaIndex (1,5,8),true,(257407/1000000)⟩, ⟨areaIndex (0,5,8),true,(177737/1000000)⟩, ⟨areaIndex (0,3,4),true,(2601/15625)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 19,[4, 10, 291],⟨areaIndex (0,3,5),true,(44121/100000)⟩⟩, .regular ⟨.polynomial 20,[317, 11, 9],⟨areaIndex (0,4,5),true,(372599/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[300, 297, 8],⟨areaIndex (2,5,8),true,(292739/1000000)⟩⟩, .regular ⟨.polynomial 23,[294, 47, 9],⟨areaIndex (3,5,7),true,(328297/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[28],⟨areaIndex (2,4,9),false,(149117/500000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (0,2,5),true,(372599/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[31],⟨areaIndex (3,4,5),false,(33949/125000)⟩⟩, .regular ⟨.polynomial 55,[31],⟨areaIndex (2,3,4),false,(149117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[289, 11, 327, 22, 324, 10, 301],⟨areaIndex (4,7,8),true,(10203/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[285, 17, 19, 325, 32, 27, 35],⟨areaIndex (1,3,8),true,(88557/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[286, 18, 20, 326, 47, 315, 15],⟨areaIndex (1,7,8),true,(112451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[287, 19, 21, 327, 330, 52, 7],⟨areaIndex (3,7,8),true,(16149/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(16149/125000)⟩, ⟨areaIndex (1,7,8),true,(112451/1000000)⟩, ⟨areaIndex (1,3,8),true,(88557/250000)⟩,
   ⟨areaIndex (4,7,8),true,(10203/100000)⟩, ⟨areaIndex (2,3,4),false,(149117/500000)⟩, ⟨areaIndex (3,4,5),false,(33949/125000)⟩,
   ⟨areaIndex (0,2,5),true,(372599/1000000)⟩, ⟨areaIndex (2,4,9),false,(149117/500000)⟩, ⟨areaIndex (3,5,7),true,(328297/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(292739/1000000)⟩, ⟨areaIndex (0,4,5),true,(372599/1000000)⟩, ⟨areaIndex (0,3,5),true,(44121/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[288, 20, 22, 328, 32, 304, 28],⟨areaIndex (3,8,9),true,(38751/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[285, 25, 318, 20, 49, 13, 329],⟨areaIndex (0,7,8),true,(28401/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[48, 309, 3, 21, 32, 317, 307],⟨areaIndex (3,4,7),true,(63963/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[283, 306, 24, 5, 283],⟨areaIndex (1,5,8),false,(542943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[284, 307, 25, 6, 29, 41],⟨areaIndex (2,3,8),true,(275627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[285, 308, 26, 7, 32, 251],⟨areaIndex (2,5,8),false,(237489/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[252, 14, 316, 21, 345, 41, 343],⟨areaIndex (0,1,7),true,(457/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[253, 15, 317, 22, 11, 12],⟨areaIndex (3,4,7),false,(130781/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[254, 311, 17, 3, 347, 43, 345],⟨areaIndex (0,1,8),true,(15989/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[255, 312, 18, 4, 15, 20],⟨areaIndex (0,5,8),true,(180607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[256, 313, 19, 5, 295, 293],⟨areaIndex (1,2,8),false,(669899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[257, 314, 20, 6, 38, 49],⟨areaIndex (1,5,8),true,(51653/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(51653/200000)⟩, ⟨areaIndex (1,2,8),false,(669899/1000000)⟩, ⟨areaIndex (0,5,8),true,(180607/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(15989/100000)⟩, ⟨areaIndex (3,4,7),false,(130781/500000)⟩, ⟨areaIndex (0,1,7),true,(457/4000)⟩,
   ⟨areaIndex (2,5,8),false,(237489/500000)⟩, ⟨areaIndex (2,3,8),true,(275627/1000000)⟩, ⟨areaIndex (1,5,8),false,(542943/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(63963/500000)⟩, ⟨areaIndex (0,7,8),true,(28401/200000)⟩, ⟨areaIndex (3,8,9),true,(38751/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[258, 315, 21, 7, 258],⟨areaIndex (2,3,8),false,(521261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[259, 316, 22, 8, 49, 319],⟨areaIndex (4,5,8),true,(25493/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[8, 32, 321, 324, 20, 26],⟨areaIndex (0,2,7),true,(147171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 33, 322, 325, 51, 29],⟨areaIndex (2,4,7),true,(86023/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 34, 323, 326, 329, 44, 15],⟨areaIndex (3,7,9),true,(15363/100000)⟩⟩, .regular ⟨.polynomial 30,[18, 35],⟨areaIndex (1,3,5),true,(18151/25000)⟩⟩,
   .regular ⟨.polynomial 31,[325, 18],⟨areaIndex (2,3,5),true,(364521/500000)⟩⟩, .regular ⟨.polynomial 32,[326, 22],⟨areaIndex (2,4,5),true,(17547/25000)⟩⟩,
   .regular ⟨.polynomial 33,[13, 351, 339],⟨areaIndex (0,1,3),true,(1201/4000)⟩⟩, .regular ⟨.polynomial 34,[6, 19, 328],⟨areaIndex (0,2,8),true,(11943/31250)⟩⟩,
   .regular ⟨.polynomial 35,[38, 12, 325],⟨areaIndex (0,3,5),true,(5551/12500)⟩⟩, .regular ⟨.polynomial 36,[354, 349, 6],⟨areaIndex (0,3,9),true,(33963/100000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(33963/100000)⟩, ⟨areaIndex (0,3,5),true,(5551/12500)⟩, ⟨areaIndex (0,2,8),true,(11943/31250)⟩,
   ⟨areaIndex (0,1,3),true,(1201/4000)⟩, ⟨areaIndex (2,4,5),true,(17547/25000)⟩, ⟨areaIndex (2,3,5),true,(364521/500000)⟩,
   ⟨areaIndex (1,3,5),true,(18151/25000)⟩, ⟨areaIndex (3,7,9),true,(15363/100000)⟩, ⟨areaIndex (2,4,7),true,(86023/500000)⟩,
   ⟨areaIndex (0,2,7),true,(147171/1000000)⟩, ⟨areaIndex (4,5,8),true,(25493/250000)⟩, ⟨areaIndex (2,3,8),false,(521261/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 38,[43, 341, 8],⟨areaIndex (1,2,4),true,(99721/250000)⟩⟩, .regular ⟨.polynomial 59,[44, 26, 332],⟨areaIndex (1,2,8),true,(339289/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[345, 343, 23],⟨areaIndex (1,3,4),true,(156963/500000)⟩⟩, .regular ⟨.polynomial 40,[40, 15, 13],⟨areaIndex (1,4,5),true,(481373/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[331, 27, 324],⟨areaIndex (3,5,9),true,(85251/250000)⟩⟩, .regular ⟨.polynomial 4,[368, 9, 35, 4, 321],⟨areaIndex (1,2,5),true,(242631/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[36, 337, 8, 340, 24],⟨areaIndex (0,2,7),true,(147783/1000000)⟩⟩, .regular ⟨.polynomial 45,[6, 344, 353, 346, 38],⟨areaIndex (1,2,3),true,(80657/500000)⟩⟩,
   .regular ⟨.polynomial 7,[12, 339, 46, 342, 26],⟨areaIndex (2,4,7),true,(172069/1000000)⟩⟩, .regular ⟨.polynomial 46,[12, 339, 10, 6, 313],⟨areaIndex (0,3,4),true,(5281/31250)⟩⟩,
   .regular ⟨.polynomial 47,[40, 337, 11, 43, 280],⟨areaIndex (0,5,8),true,(181533/1000000)⟩⟩, .regular ⟨.polynomial 10,[15, 338, 44, 341, 281],⟨areaIndex (4,5,8),true,(3187/31250)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(3187/31250)⟩, ⟨areaIndex (0,5,8),true,(181533/1000000)⟩, ⟨areaIndex (0,3,4),true,(5281/31250)⟩,
   ⟨areaIndex (2,4,7),true,(172069/1000000)⟩, ⟨areaIndex (1,2,3),true,(80657/500000)⟩, ⟨areaIndex (0,2,7),true,(147783/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(242631/1000000)⟩, ⟨areaIndex (3,5,9),true,(85251/250000)⟩, ⟨areaIndex (1,4,5),true,(481373/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(156963/500000)⟩, ⟨areaIndex (1,2,8),true,(339289/1000000)⟩, ⟨areaIndex (1,2,4),true,(99721/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 58,[355, 3, 353, 51, 28],⟨areaIndex (1,2,7),true,(134927/1000000)⟩⟩, .regular ⟨.polynomial 60,[11, 340, 39, 46, 24],⟨areaIndex (1,5,8),true,(259467/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[348, 51, 345, 10, 47, 355, 322],⟨areaIndex (5,7,8),true,(107307/1000000)⟩⟩, .regular ⟨.polynomial 13,[20, 40, 342, 2, 48, 358, 26],⟨areaIndex (1,5,7),true,(29197/125000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 49, 345, 46, 368, 21, 318],⟨areaIndex (0,3,8),true,(172331/1000000)⟩⟩, .regular ⟨.polynomial 15,[23, 348, 344, 4, 43, 351, 37],⟨areaIndex (2,3,7),true,(208149/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[377, 345, 370, 23, 20, 348, 331],⟨areaIndex (2,4,8),true,(177451/1000000)⟩⟩, .regular ⟨.polynomial 17,[22, 7, 25, 371, 380, 348, 332],⟨areaIndex (1,4,8),true,(60667/500000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 42, 351],⟨areaIndex (0,2,8),true,(95697/250000)⟩⟩, .regular ⟨.polynomial 19,[4, 10, 348],⟨areaIndex (0,3,5),true,(27929/62500)⟩⟩,
   .regular ⟨.polynomial 20,[374, 11, 10],⟨areaIndex (0,4,5),true,(376517/1000000)⟩⟩, .regular ⟨.polynomial 53,[357, 354, 8],⟨areaIndex (2,5,8),true,(293307/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(293307/1000000)⟩, ⟨areaIndex (0,4,5),true,(376517/1000000)⟩, ⟨areaIndex (0,3,5),true,(27929/62500)⟩,
   ⟨areaIndex (0,2,8),true,(95697/250000)⟩, ⟨areaIndex (1,4,8),true,(60667/500000)⟩, ⟨areaIndex (2,4,8),true,(177451/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(208149/1000000)⟩, ⟨areaIndex (0,3,8),true,(172331/1000000)⟩, ⟨areaIndex (1,5,7),true,(29197/125000)⟩,
   ⟨areaIndex (5,7,8),true,(107307/1000000)⟩, ⟨areaIndex (1,5,8),true,(259467/1000000)⟩, ⟨areaIndex (1,2,7),true,(134927/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 23,[351, 48, 9],⟨areaIndex (3,5,7),true,(329499/1000000)⟩⟩, .regular ⟨.polynomial 25,[29],⟨areaIndex (2,4,9),false,(7453/25000)⟩⟩,
   .regular ⟨.polynomial 28,[3],⟨areaIndex (0,2,5),true,(376517/1000000)⟩⟩, .regular ⟨.polynomial 29,[32],⟨areaIndex (3,4,5),false,(135479/500000)⟩⟩,
   .regular ⟨.polynomial 55,[32],⟨areaIndex (2,3,4),false,(7453/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[346, 11, 384, 22, 381, 10, 358],⟨areaIndex (4,7,8),true,(51043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[342, 18, 19, 382, 33, 27, 36],⟨areaIndex (1,3,8),true,(88621/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[343, 19, 20, 383, 48, 372, 15],⟨areaIndex (1,7,8),true,(56321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[344, 20, 21, 384, 387, 53, 7],⟨areaIndex (3,7,8),true,(64759/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[345, 21, 22, 385, 33, 361, 28],⟨areaIndex (3,8,9),true,(77571/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[342, 25, 375, 21, 49, 13, 386],⟨areaIndex (0,7,8),true,(142569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[48, 366, 3, 22, 32, 374, 364],⟨areaIndex (3,4,7),true,(25589/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(25589/200000)⟩, ⟨areaIndex (0,7,8),true,(142569/1000000)⟩, ⟨areaIndex (3,8,9),true,(77571/500000)⟩,
   ⟨areaIndex (3,7,8),true,(64759/500000)⟩, ⟨areaIndex (1,7,8),true,(56321/500000)⟩, ⟨areaIndex (1,3,8),true,(88621/250000)⟩,
   ⟨areaIndex (4,7,8),true,(51043/500000)⟩, ⟨areaIndex (2,3,4),false,(7453/25000)⟩, ⟨areaIndex (3,4,5),false,(135479/500000)⟩,
   ⟨areaIndex (0,2,5),true,(376517/1000000)⟩, ⟨areaIndex (2,4,9),false,(7453/25000)⟩, ⟨areaIndex (3,5,7),true,(329499/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[340, 363, 22, 5, 340],⟨areaIndex (1,5,8),false,(542687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[341, 364, 23, 6, 29, 42],⟨areaIndex (2,3,8),true,(5523/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[342, 365, 24, 7, 32, 308],⟨areaIndex (2,5,8),false,(94863/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[309, 14, 373, 21, 10, 11],⟨areaIndex (3,4,7),false,(261319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[310, 367, 16, 2, 403, 43, 401],⟨areaIndex (0,1,8),true,(8001/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[311, 368, 17, 3, 14, 19],⟨areaIndex (0,5,8),true,(91557/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[312, 369, 18, 4, 351, 349],⟨areaIndex (1,2,8),false,(83731/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[313, 370, 19, 5, 37, 49],⟨areaIndex (1,5,8),true,(129833/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[314, 371, 20, 6, 314],⟨areaIndex (2,3,8),false,(520693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[315, 372, 21, 7, 49, 375],⟨areaIndex (4,5,8),true,(51021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[7, 31, 377, 380, 19, 25],⟨areaIndex (0,2,7),true,(74439/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 32, 378, 381, 51, 28],⟨areaIndex (2,4,7),true,(43103/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(43103/250000)⟩, ⟨areaIndex (0,2,7),true,(74439/500000)⟩, ⟨areaIndex (4,5,8),true,(51021/500000)⟩,
   ⟨areaIndex (2,3,8),false,(520693/1000000)⟩, ⟨areaIndex (1,5,8),true,(129833/500000)⟩, ⟨areaIndex (1,2,8),false,(83731/125000)⟩,
   ⟨areaIndex (0,5,8),true,(91557/500000)⟩, ⟨areaIndex (0,1,8),true,(8001/50000)⟩, ⟨areaIndex (3,4,7),false,(261319/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(94863/200000)⟩, ⟨areaIndex (2,3,8),true,(5523/20000)⟩, ⟨areaIndex (1,5,8),false,(542687/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 33, 379, 382, 385, 43, 14],⟨areaIndex (3,7,9),true,(153811/1000000)⟩⟩, .regular ⟨.polynomial 30,[17, 34],⟨areaIndex (1,3,5),true,(726799/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[381, 17],⟨areaIndex (2,3,5),true,(91171/125000)⟩⟩, .regular ⟨.polynomial 32,[382, 21],⟨areaIndex (2,4,5),true,(43871/62500)⟩⟩,
   .regular ⟨.polynomial 34,[5, 17, 383],⟨areaIndex (0,2,8),true,(384447/1000000)⟩⟩, .regular ⟨.polynomial 35,[36, 11, 380],⟨areaIndex (0,3,5),true,(89689/200000)⟩⟩,
   .regular ⟨.polynomial 36,[409, 404, 5],⟨areaIndex (0,3,9),true,(339811/1000000)⟩⟩, .regular ⟨.polynomial 38,[42, 396, 7],⟨areaIndex (1,2,4),true,(400339/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[43, 24, 387],⟨areaIndex (1,2,8),true,(340569/1000000)⟩⟩, .regular ⟨.polynomial 39,[400, 398, 21],⟨areaIndex (1,3,4),true,(62789/200000)⟩⟩,
   .regular ⟨.polynomial 40,[38, 14, 12],⟨areaIndex (1,4,5),true,(241521/500000)⟩⟩, .regular ⟨.polynomial 42,[386, 25, 379],⟨areaIndex (3,5,9),true,(170571/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(170571/500000)⟩, ⟨areaIndex (1,4,5),true,(241521/500000)⟩, ⟨areaIndex (1,3,4),true,(62789/200000)⟩,
   ⟨areaIndex (1,2,8),true,(340569/1000000)⟩, ⟨areaIndex (1,2,4),true,(400339/1000000)⟩, ⟨areaIndex (0,3,9),true,(339811/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(89689/200000)⟩, ⟨areaIndex (0,2,8),true,(384447/1000000)⟩, ⟨areaIndex (2,4,5),true,(43871/62500)⟩,
   ⟨areaIndex (2,3,5),true,(91171/125000)⟩, ⟨areaIndex (1,3,5),true,(726799/1000000)⟩, ⟨areaIndex (3,7,9),true,(153811/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 4,[423, 8, 33, 4, 376],⟨areaIndex (1,2,5),true,(245031/1000000)⟩⟩, .regular ⟨.polynomial 56,[34, 392, 8, 395, 22],⟨areaIndex (0,2,7),true,(149203/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 399, 408, 401, 36],⟨areaIndex (1,2,3),true,(16183/100000)⟩⟩, .regular ⟨.polynomial 7,[11, 394, 44, 397, 24],⟨areaIndex (2,4,7),true,(172423/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[67, 394, 10, 6, 368],⟨areaIndex (0,3,4),true,(34077/200000)⟩⟩, .regular ⟨.polynomial 47,[38, 392, 11, 41, 335],⟨areaIndex (0,5,8),true,(1469/8000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 393, 42, 396, 336],⟨areaIndex (4,5,8),true,(3189/31250)⟩⟩, .regular ⟨.polynomial 58,[410, 3, 408, 49, 27],⟨areaIndex (1,2,7),true,(1693/12500)⟩⟩,
   .regular ⟨.polynomial 60,[11, 395, 37, 44, 23],⟨areaIndex (1,5,8),true,(260509/1000000)⟩⟩, .regular ⟨.polynomial 48,[403, 49, 400, 10, 45, 410, 377],⟨areaIndex (5,7,8),true,(107599/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[19, 38, 397, 2, 46, 413, 25],⟨areaIndex (1,5,7),true,(117181/500000)⟩⟩, .regular ⟨.polynomial 14,[6, 47, 400, 44, 423, 20, 373],⟨areaIndex (0,3,8),true,(173351/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(173351/1000000)⟩, ⟨areaIndex (1,5,7),true,(117181/500000)⟩, ⟨areaIndex (5,7,8),true,(107599/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(260509/1000000)⟩, ⟨areaIndex (1,2,7),true,(1693/12500)⟩, ⟨areaIndex (4,5,8),true,(3189/31250)⟩,
   ⟨areaIndex (0,5,8),true,(1469/8000)⟩, ⟨areaIndex (0,3,4),true,(34077/200000)⟩, ⟨areaIndex (2,4,7),true,(172423/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(16183/100000)⟩, ⟨areaIndex (0,2,7),true,(149203/1000000)⟩, ⟨areaIndex (1,2,5),true,(245031/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 15,[22, 403, 399, 4, 41, 406, 35],⟨areaIndex (2,3,7),true,(208509/1000000)⟩⟩, .regular ⟨.polynomial 16,[432, 400, 425, 22, 20, 403, 386],⟨areaIndex (2,4,8),true,(7109/40000)⟩⟩,
   .regular ⟨.polynomial 17,[77, 7, 24, 426, 435, 403, 387],⟨areaIndex (1,4,8),true,(121437/1000000)⟩⟩, .regular ⟨.polynomial 51,[13, 40, 406],⟨areaIndex (0,2,8),true,(96193/250000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 10, 403],⟨areaIndex (0,3,5),true,(56247/125000)⟩⟩, .regular ⟨.polynomial 20,[429, 11, 10],⟨areaIndex (0,4,5),true,(378673/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[412, 409, 8],⟨areaIndex (2,5,8),true,(293599/1000000)⟩⟩, .regular ⟨.polynomial 23,[406, 46, 9],⟨areaIndex (3,5,7),true,(330117/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[28],⟨areaIndex (2,4,9),false,(18629/62500)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (0,2,5),true,(378673/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[31],⟨areaIndex (3,4,5),false,(33829/125000)⟩⟩, .regular ⟨.polynomial 55,[31],⟨areaIndex (2,3,4),false,(18629/62500)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(18629/62500)⟩, ⟨areaIndex (3,4,5),false,(33829/125000)⟩, ⟨areaIndex (0,2,5),true,(378673/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(18629/62500)⟩, ⟨areaIndex (3,5,7),true,(330117/1000000)⟩, ⟨areaIndex (2,5,8),true,(293599/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(378673/1000000)⟩, ⟨areaIndex (0,3,5),true,(56247/125000)⟩, ⟨areaIndex (0,2,8),true,(96193/250000)⟩,
   ⟨areaIndex (1,4,8),true,(121437/1000000)⟩, ⟨areaIndex (2,4,8),true,(7109/40000)⟩, ⟨areaIndex (2,3,7),true,(208509/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[401, 11, 439, 22, 436, 10, 413],⟨areaIndex (4,7,8),true,(20423/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[397, 18, 19, 437, 88, 27, 35],⟨areaIndex (1,3,8),true,(44327/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[398, 19, 20, 438, 103, 427, 15],⟨areaIndex (1,7,8),true,(56369/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[399, 20, 21, 439, 442, 51, 7],⟨areaIndex (3,7,8),true,(12969/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[400, 21, 22, 440, 33, 416, 28],⟨areaIndex (3,8,9),true,(77601/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[397, 25, 430, 21, 48, 13, 441],⟨areaIndex (0,7,8),true,(71433/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[47, 421, 3, 22, 32, 429, 419],⟨areaIndex (3,4,7),true,(63977/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[395, 418, 22, 5, 395],⟨areaIndex (1,5,8),false,(108511/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[396, 419, 23, 6, 29, 41],⟨areaIndex (2,3,8),true,(69103/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[397, 420, 24, 7, 32, 363],⟨areaIndex (2,5,8),false,(29623/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[364, 14, 428, 21, 10, 11],⟨areaIndex (3,4,7),false,(65299/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[365, 422, 16, 2, 13, 18],⟨areaIndex (0,5,8),true,(92243/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(92243/500000)⟩, ⟨areaIndex (3,4,7),false,(65299/250000)⟩, ⟨areaIndex (2,5,8),false,(29623/62500)⟩,
   ⟨areaIndex (2,3,8),true,(69103/250000)⟩, ⟨areaIndex (1,5,8),false,(108511/200000)⟩, ⟨areaIndex (3,4,7),true,(63977/500000)⟩,
   ⟨areaIndex (0,7,8),true,(71433/500000)⟩, ⟨areaIndex (3,8,9),true,(77601/500000)⟩, ⟨areaIndex (3,7,8),true,(12969/100000)⟩,
   ⟨areaIndex (1,7,8),true,(56369/500000)⟩, ⟨areaIndex (1,3,8),true,(44327/125000)⟩, ⟨areaIndex (4,7,8),true,(20423/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[366, 423, 17, 3, 405, 403],⟨areaIndex (1,2,8),false,(669821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[367, 424, 18, 4, 367],⟨areaIndex (2,3,8),false,(520401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[368, 425, 19, 5, 46, 428],⟨areaIndex (4,5,8),true,(51039/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[5, 29, 430, 433, 17, 23],⟨areaIndex (0,2,7),true,(149799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 30, 431, 434, 48, 26],⟨areaIndex (2,4,7),true,(172603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[7, 31, 432, 435, 438, 41, 12],⟨areaIndex (3,7,9),true,(76947/500000)⟩⟩,
   .regular ⟨.polynomial 30,[15, 32],⟨areaIndex (1,3,5),true,(727187/1000000)⟩⟩, .regular ⟨.polynomial 31,[434, 15],⟨areaIndex (2,3,5),true,(36477/50000)⟩⟩,
   .regular ⟨.polynomial 32,[435, 19],⟨areaIndex (2,4,5),true,(140393/200000)⟩⟩, .regular ⟨.polynomial 34,[5, 15, 436],⟨areaIndex (0,2,8),true,(77133/200000)⟩⟩,
   .regular ⟨.polynomial 35,[34, 10, 433],⟨areaIndex (0,3,5),true,(450837/1000000)⟩⟩, .regular ⟨.polynomial 36,[462, 457, 5],⟨areaIndex (0,3,9),true,(169947/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(169947/500000)⟩, ⟨areaIndex (0,3,5),true,(450837/1000000)⟩, ⟨areaIndex (0,2,8),true,(77133/200000)⟩,
   ⟨areaIndex (2,4,5),true,(140393/200000)⟩, ⟨areaIndex (2,3,5),true,(36477/50000)⟩, ⟨areaIndex (1,3,5),true,(727187/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(76947/500000)⟩, ⟨areaIndex (2,4,7),true,(172603/1000000)⟩, ⟨areaIndex (0,2,7),true,(149799/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(51039/500000)⟩, ⟨areaIndex (2,3,8),false,(520401/1000000)⟩, ⟨areaIndex (1,2,8),false,(669821/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 38,[40, 449, 7],⟨areaIndex (1,2,4),true,(401043/1000000)⟩⟩, .regular ⟨.polynomial 59,[41, 22, 440],⟨areaIndex (1,2,8),true,(170589/500000)⟩⟩,
   .regular ⟨.polynomial 39,[453, 451, 19],⟨areaIndex (1,3,4),true,(156977/500000)⟩⟩, .regular ⟨.polynomial 40,[36, 42, 12],⟨areaIndex (1,4,5),true,(60503/125000)⟩⟩,
   .regular ⟨.polynomial 42,[439, 23, 432],⟨areaIndex (3,5,9),true,(170601/500000)⟩⟩, .regular ⟨.polynomial 4,[476, 8, 31, 4, 429],⟨areaIndex (1,2,5),true,(61579/250000)⟩⟩,
   .regular ⟨.polynomial 56,[32, 445, 8, 448, 20],⟨areaIndex (0,2,7),true,(5999/40000)⟩⟩, .regular ⟨.polynomial 45,[6, 452, 461, 454, 34],⟨areaIndex (1,2,3),true,(1013/6250)⟩⟩,
   .regular ⟨.polynomial 7,[11, 447, 42, 450, 22],⟨areaIndex (2,4,7),true,(172609/1000000)⟩⟩, .regular ⟨.polynomial 46,[120, 447, 10, 6, 421],⟨areaIndex (0,3,4),true,(171147/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[36, 445, 11, 39, 388],⟨areaIndex (0,5,8),true,(36953/200000)⟩⟩, .regular ⟨.polynomial 10,[14, 446, 40, 449, 389],⟨areaIndex (4,5,8),true,(319/3125)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(319/3125)⟩, ⟨areaIndex (0,5,8),true,(36953/200000)⟩, ⟨areaIndex (0,3,4),true,(171147/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(172609/1000000)⟩, ⟨areaIndex (1,2,3),true,(1013/6250)⟩, ⟨areaIndex (0,2,7),true,(5999/40000)⟩,
   ⟨areaIndex (1,2,5),true,(61579/250000)⟩, ⟨areaIndex (3,5,9),true,(170601/500000)⟩, ⟨areaIndex (1,4,5),true,(60503/125000)⟩,
   ⟨areaIndex (1,3,4),true,(156977/500000)⟩, ⟨areaIndex (1,2,8),true,(170589/500000)⟩, ⟨areaIndex (1,2,4),true,(401043/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 58,[463, 3, 461, 47, 25],⟨areaIndex (1,2,7),true,(67849/500000)⟩⟩, .regular ⟨.polynomial 60,[11, 448, 35, 42, 23],⟨areaIndex (1,5,8),true,(130519/500000)⟩⟩,
   .regular ⟨.polynomial 48,[456, 47, 453, 10, 43, 463, 430],⟨areaIndex (5,7,8),true,(26941/250000)⟩⟩, .regular ⟨.polynomial 13,[19, 36, 450, 2, 44, 466, 25],⟨areaIndex (1,5,7),true,(58691/250000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 45, 453, 42, 476, 20, 426],⟨areaIndex (0,3,8),true,(86953/500000)⟩⟩, .regular ⟨.polynomial 15,[22, 456, 452, 4, 39, 459, 33],⟨areaIndex (2,3,7),true,(208693/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[485, 453, 478, 22, 20, 456, 439],⟨areaIndex (2,4,8),true,(11117/62500)⟩⟩, .regular ⟨.polynomial 17,[130, 7, 24, 479, 488, 456, 440],⟨areaIndex (1,4,8),true,(7593/62500)⟩⟩,
   .regular ⟨.polynomial 19,[3, 9, 455],⟨areaIndex (0,3,5),true,(451671/1000000)⟩⟩, .regular ⟨.polynomial 20,[481, 10, 9],⟨areaIndex (0,4,5),true,(75969/200000)⟩⟩,
   .regular ⟨.polynomial 53,[464, 461, 7],⟨areaIndex (2,5,8),true,(73441/250000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (0,2,5),true,(75969/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(75969/200000)⟩, ⟨areaIndex (2,5,8),true,(73441/250000)⟩, ⟨areaIndex (0,4,5),true,(75969/200000)⟩,
   ⟨areaIndex (0,3,5),true,(451671/1000000)⟩, ⟨areaIndex (1,4,8),true,(7593/62500)⟩, ⟨areaIndex (2,4,8),true,(11117/62500)⟩,
   ⟨areaIndex (2,3,7),true,(208693/1000000)⟩, ⟨areaIndex (0,3,8),true,(86953/500000)⟩, ⟨areaIndex (1,5,7),true,(58691/250000)⟩,
   ⟨areaIndex (5,7,8),true,(26941/250000)⟩, ⟨areaIndex (1,5,8),true,(130519/500000)⟩, ⟨areaIndex (1,2,7),true,(67849/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[449, 6, 487, 17, 484, 5, 461],⟨areaIndex (4,7,8),true,(102131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[445, 13, 14, 485, 136, 22, 30],⟨areaIndex (1,3,8),true,(70937/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[446, 14, 15, 486, 151, 475, 10],⟨areaIndex (1,7,8),true,(112787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[447, 15, 16, 487, 27, 463, 22],⟨areaIndex (3,8,9),true,(155231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[39, 467, 1, 15, 25, 475, 465],⟨areaIndex (3,4,7),true,(63979/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[441, 464, 15, 3, 21, 33],⟨areaIndex (2,3,8),true,(69137/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[442, 465, 16, 4, 24, 408],⟨areaIndex (2,5,8),false,(59223/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[409, 466, 8, 1, 7, 10],⟨areaIndex (0,5,8),true,(185237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[410, 467, 9, 2, 410],⟨areaIndex (2,3,8),false,(130059/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[411, 468, 10, 3, 36, 471],⟨areaIndex (4,5,8),true,(102097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 19, 473, 476, 37, 15],⟨areaIndex (2,4,7),true,(5397/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[4, 20, 474, 477, 480, 30, 7],⟨areaIndex (3,7,9),true,(30787/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(30787/200000)⟩, ⟨areaIndex (2,4,7),true,(5397/31250)⟩, ⟨areaIndex (4,5,8),true,(102097/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(130059/250000)⟩, ⟨areaIndex (0,5,8),true,(185237/1000000)⟩, ⟨areaIndex (2,5,8),false,(59223/125000)⟩,
   ⟨areaIndex (2,3,8),true,(69137/250000)⟩, ⟨areaIndex (3,4,7),true,(63979/500000)⟩, ⟨areaIndex (3,8,9),true,(155231/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(112787/1000000)⟩, ⟨areaIndex (1,3,8),true,(70937/200000)⟩, ⟨areaIndex (4,7,8),true,(102131/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 30,[9, 21],⟨areaIndex (1,3,5),true,(727401/1000000)⟩⟩, .regular ⟨.polynomial 32,[476, 12],⟨areaIndex (2,4,5),true,(701981/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[21, 6, 473],⟨areaIndex (0,3,5),true,(452143/1000000)⟩⟩, .regular ⟨.polynomial 36,[502, 497, 3],⟨areaIndex (0,3,9),true,(67987/200000)⟩⟩,
   .regular ⟨.polynomial 38,[27, 489, 5],⟨areaIndex (1,2,4),true,(200701/500000)⟩⟩, .regular ⟨.polynomial 59,[28, 14, 480],⟨areaIndex (1,2,8),true,(68297/200000)⟩⟩,
   .regular ⟨.polynomial 39,[493, 491, 13],⟨areaIndex (1,3,4),true,(156979/500000)⟩⟩, .regular ⟨.polynomial 40,[23, 29, 9],⟨areaIndex (1,4,5),true,(484623/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[479, 16, 472],⟨areaIndex (3,5,9),true,(341231/1000000)⟩⟩, .regular ⟨.polynomial 4,[516, 7, 21, 4, 469],⟨areaIndex (1,2,5),true,(49401/200000)⟩⟩,
   .regular ⟨.polynomial 47,[22, 481, 7, 23, 424],⟨areaIndex (0,5,8),true,(18539/100000)⟩⟩, .regular ⟨.polynomial 10,[9, 482, 24, 485, 425],⟨areaIndex (4,5,8),true,(102099/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(102099/1000000)⟩, ⟨areaIndex (0,5,8),true,(18539/100000)⟩, ⟨areaIndex (1,2,5),true,(49401/200000)⟩,
   ⟨areaIndex (3,5,9),true,(341231/1000000)⟩, ⟨areaIndex (1,4,5),true,(484623/1000000)⟩, ⟨areaIndex (1,3,4),true,(156979/500000)⟩,
   ⟨areaIndex (1,2,8),true,(68297/200000)⟩, ⟨areaIndex (1,2,4),true,(200701/500000)⟩, ⟨areaIndex (0,3,9),true,(67987/200000)⟩,
   ⟨areaIndex (0,3,5),true,(452143/1000000)⟩, ⟨areaIndex (2,4,5),true,(701981/1000000)⟩, ⟨areaIndex (1,3,5),true,(727401/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 60,[6, 483, 22, 25, 15],⟨areaIndex (1,5,8),true,(261327/1000000)⟩⟩, .regular ⟨.polynomial 48,[491, 29, 488, 5, 26, 498, 465],⟨areaIndex (5,7,8),true,(53931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[470, 2, 3, 510, 161, 7, 13],⟨areaIndex (1,3,8),true,(354723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[471, 3, 4, 511, 11, 487, 6],⟨areaIndex (3,8,9),true,(77623/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[464, 487, 3, 1, 6, 430],⟨areaIndex (2,5,8),false,(94737/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[0, 3, 492, 495, 498, 8, 1],⟨areaIndex (3,7,9),true,(38489/250000)⟩⟩,
   .regular ⟨.polynomial 36,[517, 512, 0],⟨areaIndex (0,3,9),true,(84989/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(84989/250000)⟩, ⟨areaIndex (3,7,9),true,(38489/250000)⟩, ⟨areaIndex (2,5,8),false,(94737/200000)⟩,
   ⟨areaIndex (3,8,9),true,(77623/500000)⟩, ⟨areaIndex (1,3,8),true,(354723/1000000)⟩, ⟨areaIndex (5,7,8),true,(53931/500000)⟩,
   ⟨areaIndex (1,5,8),true,(261327/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(84989/250000)⟩]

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
  have hsub : exported.all (state38.contains) = true := by decide +kernel
  intro e he
  exact hb39 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppmmpmStage0
