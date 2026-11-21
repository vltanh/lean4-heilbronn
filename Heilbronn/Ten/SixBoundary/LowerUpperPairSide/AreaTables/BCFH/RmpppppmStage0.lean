module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmpppppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(58979/100000)), ((21139/200000),(568027/1000000)), ((53991/100000),(881577/1000000)), ((482913/1000000),(907/1000)), ((53991/100000),(881577/1000000)), ((530073/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((4539/20000),(45523/62500)), ((119863/1000000),(325041/500000)), ((23107/125000),(665541/1000000)), ((409909/1000000),(889809/1000000)), ((71/100),(1)), ((119863/1000000),(681291/1000000))]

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
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,7) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(82792582381/100000000000)⟩, ⟨areaIndex (2,5,8),false,(133984059633/200000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(94978837/100000000)⟩, ⟨areaIndex (2,3,4),false,(46009/100000)⟩, ⟨areaIndex (1,5,9),false,(193262810449/200000000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(136923386341/200000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(670455177077/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(86943504017/100000000000)⟩, ⟨areaIndex (0,1,9),false,(641765038527/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(1505911309/2000000000)⟩,
   ⟨areaIndex (0,1,3),false,(76997384467/100000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(13056495983/100000000000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(53991/100000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (82792582381/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (133984059633/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (94978837/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (46009/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (193262810449/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (136923386341/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (670455177077/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (86943504017/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (641765038527/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (1505911309/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (76997384467/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (13056495983/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (53991/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 1 2 3 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 7 2 3 5 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 7 2 3 5 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 5 0 3 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 5 0 2 4 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 4 8 0 1 3 5

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 7 8 2 3 4 5

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 9 0 1 3 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,1,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,2,4,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,5,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (4,5,7,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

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

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,1,3) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,2,3) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,2,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,3,5) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,2,4) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,3,4) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,4,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,5,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 1 4 2 5 7 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 1 7 2 3 4 9

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 2 5 0 3 7 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 2 7 1 3 5 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 7 9 0 2 3 5

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,2,7,8)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (0,2,7,9)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (1,2,7,8)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (2,5,7,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def terms59 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation60 : Relation := .fan (1,2,8) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (3,5,7) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨5,0,2,3,7⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨8,1,2,3,5⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 0 3 2 5 7 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 2 5 0 3 4 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (1,3,4,8)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .fan (1,3,8) 7

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (2,3,5) 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 3 5 2 4 7 8

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (1,3,5,8)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (2,5,7,9)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .fan (1,3,5) 8

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨2,5,7,8,9⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 1 7 2 3 5 9

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 2 5 0 3 7 8

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .affine (2,3,5,7)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 0 7 2 3 4 9

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨3,2,4,8,9⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 4 8 2 3 5 9

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .affine (1,2,3,7)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (1,2,5,8)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (1,3,4,7)

def clause85 : Clause := [(relation85.index facts true).getD []]

def terms86 : SignedPoly := [((-1),[(0,3,4),(0,4,7)]), ((-1023/1000),[(0,3,4)]), ((1023/1000),[(3,4,7)])]

def clause86 : Clause := [(terms86.index facts).getD []]

theorem clause86_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause86).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms86 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 3) (c := 9) (d := 7) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms86,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation87 : Relation := .fan (0,4,5) 8

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .six 1 5 0 3 7 9

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .six 1 7 0 3 4 5

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .six 4 7 2 3 5 9

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .affine (1,2,3,7)

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .affine (1,3,4,5)

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .affine (1,4,7,9)

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .fan (4,5,7) 8

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .plucker ⟨8,3,4,5,7⟩

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .six 0 7 1 4 5 9

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .six 1 7 0 3 4 8

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .affine (0,4,5,7)

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .affine (1,2,5,7)

def clause108 : Clause := [(relation108.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   clause59_holds S hs,
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   clause86_holds S hs,
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 29, 24],⟨areaIndex (2,3,8),false,(577789/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 30, 23],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[64, 53, 62, 59, 19],⟨areaIndex (0,2,5),true,(50573/500000)⟩⟩, .regular ⟨.polynomial 3,[65, 35, 0, 49, 17],⟨areaIndex (1,2,5),true,(52611/500000)⟩⟩,
   .regular ⟨.polynomial 4,[36, 32, 35, 34, 5],⟨areaIndex (2,4,7),true,(109253/1000000)⟩⟩, .regular ⟨.polynomial 5,[52, 29, 44, 39, 12],⟨areaIndex (2,3,8),true,(204283/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[40, 31, 39, 33, 10],⟨areaIndex (3,5,9),true,(159079/1000000)⟩⟩, .regular ⟨.polynomial 7,[67, 39, 58, 3, 13],⟨areaIndex (0,2,5),true,(6657/62500)⟩⟩,
   .regular ⟨.polynomial 8,[4, 32, 49, 37, 11],⟨areaIndex (1,5,8),true,(42833/200000)⟩⟩, .regular ⟨.polynomial 9,[41, 33, 38, 36, 12],⟨areaIndex (4,5,8),true,(11909/125000)⟩⟩,
   .regular ⟨.polynomial 10,[65, 0, 60, 39, 8],⟨areaIndex (0,5,8),true,(103081/1000000)⟩⟩, .regular ⟨.polynomial 11,[35, 73, 40, 72, 5, 71, 14],⟨areaIndex (0,1,8),true,(22213/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(22213/200000)⟩, ⟨areaIndex (0,5,8),true,(103081/1000000)⟩, ⟨areaIndex (4,5,8),true,(11909/125000)⟩,
   ⟨areaIndex (1,5,8),true,(42833/200000)⟩, ⟨areaIndex (0,2,5),true,(6657/62500)⟩, ⟨areaIndex (3,5,9),true,(159079/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(204283/1000000)⟩, ⟨areaIndex (2,4,7),true,(109253/1000000)⟩, ⟨areaIndex (1,2,5),true,(52611/500000)⟩,
   ⟨areaIndex (0,2,5),true,(50573/500000)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩, ⟨areaIndex (2,3,8),false,(577789/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[46, 60, 5, 68, 45, 61, 12],⟨areaIndex (0,3,7),true,(3321/31250)⟩⟩, .regular ⟨.polynomial 13,[47, 50, 37, 58, 42, 53, 12],⟨areaIndex (1,5,7),true,(171581/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[67, 43, 40, 6, 64, 48, 16],⟨areaIndex (0,3,8),true,(125769/1000000)⟩⟩, .regular ⟨.polynomial 15,[72, 39, 65, 49, 70, 42, 27],⟨areaIndex (2,4,8),true,(79931/500000)⟩⟩,
   .regular ⟨.polynomial 16,[77, 6, 57, 66, 76, 42, 28],⟨areaIndex (1,4,8),true,(113359/1000000)⟩⟩, .regular ⟨.polynomial 17,[52, 36, 44, 45, 51, 38, 19],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩,
   .regular ⟨.polynomial 18,[59, 66, 70, 54, 78, 41, 36],⟨areaIndex (5,7,9),true,(25751/200000)⟩⟩, .regular ⟨.polynomial 19,[78, 6, 59],⟨areaIndex (0,1,3),true,(18267/62500)⟩⟩,
   .regular ⟨.polynomial 20,[5, 9, 44],⟨areaIndex (0,3,5),true,(6437/20000)⟩⟩, .regular ⟨.polynomial 21,[71, 10, 11],⟨areaIndex (0,4,5),true,(291353/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[67, 60, 17],⟨areaIndex (1,2,4),true,(295253/1000000)⟩⟩, .regular ⟨.polynomial 23,[25, 7, 13],⟨areaIndex (2,5,8),false,(626443/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(626443/1000000)⟩, ⟨areaIndex (1,2,4),true,(295253/1000000)⟩, ⟨areaIndex (0,4,5),true,(291353/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(6437/20000)⟩, ⟨areaIndex (0,1,3),true,(18267/62500)⟩, ⟨areaIndex (5,7,9),true,(25751/200000)⟩,
   ⟨areaIndex (3,7,8),true,(19103/200000)⟩, ⟨areaIndex (1,4,8),true,(113359/1000000)⟩, ⟨areaIndex (2,4,8),true,(79931/500000)⟩,
   ⟨areaIndex (0,3,8),true,(125769/1000000)⟩, ⟨areaIndex (1,5,7),true,(171581/1000000)⟩, ⟨areaIndex (0,3,7),true,(3321/31250)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[48, 6, 43],⟨areaIndex (3,5,7),true,(56303/200000)⟩⟩, .regular ⟨.polynomial 25,[15, 46, 44],⟨areaIndex (4,5,7),true,(35159/125000)⟩⟩,
   .support 26 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [70, 2] ⟨areaIndex (1,2,5),true,(108151/1000000)⟩, .support 27 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [4, 35] ⟨areaIndex (1,2,3),true,(48831/500000)⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (0,2,5),true,(291353/1000000)⟩⟩, .regular ⟨.polynomial 29,[56],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 29,[64],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 30,[63],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[50, 72, 19, 91, 86, 75, 65],⟨areaIndex (2,7,9),true,(23093/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[49, 69, 81, 92, 86, 75, 58],⟨areaIndex (3,4,7),true,(125397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[47, 1, 82, 90, 84, 18, 54],⟨areaIndex (4,7,8),true,(51137/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[46, 25, 24, 85, 15, 77, 76],⟨areaIndex (1,3,8),true,(330371/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(330371/1000000)⟩, ⟨areaIndex (4,7,8),true,(51137/500000)⟩, ⟨areaIndex (3,4,7),true,(125397/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(23093/200000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(291353/1000000)⟩, ⟨areaIndex (1,2,3),true,(48831/500000)⟩,
   ⟨areaIndex (1,2,5),true,(108151/1000000)⟩, ⟨areaIndex (4,5,7),true,(35159/125000)⟩, ⟨areaIndex (3,5,7),true,(56303/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[47, 26, 25, 86, 95, 74, 22],⟨areaIndex (1,7,8),true,(51209/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[48, 27, 26, 87, 24, 3, 12],⟨areaIndex (3,7,8),true,(129817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[47, 33, 76, 83, 26, 93, 88],⟨areaIndex (0,7,8),true,(58919/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[46, 63, 30, 3, 46],⟨areaIndex (1,5,8),false,(1417/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[47, 64, 31, 4, 12, 74],⟨areaIndex (2,3,8),true,(120363/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[48, 65, 32, 5, 14, 11],⟨areaIndex (2,5,8),false,(509033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[12, 66, 71, 1, 104, 22, 102],⟨areaIndex (0,1,8),true,(154297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[13, 67, 72, 2, 14, 22],⟨areaIndex (0,5,8),true,(128877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[14, 68, 73, 3, 16, 51],⟨areaIndex (1,3,8),false,(114809/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[15, 69, 74, 4, 18, 86],⟨areaIndex (1,5,8),true,(28071/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[16, 70, 75, 5, 16],⟨areaIndex (2,3,8),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[17, 71, 76, 6, 79, 74],⟨areaIndex (4,5,8),true,(99767/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(99767/1000000)⟩, ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (1,5,8),true,(28071/125000)⟩,
   ⟨areaIndex (1,3,8),false,(114809/200000)⟩, ⟨areaIndex (0,5,8),true,(128877/1000000)⟩, ⟨areaIndex (0,1,8),true,(154297/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(509033/1000000)⟩, ⟨areaIndex (2,3,8),true,(120363/500000)⟩, ⟨areaIndex (1,5,8),false,(1417/2500)⟩,
   ⟨areaIndex (0,7,8),true,(58919/500000)⟩, ⟨areaIndex (3,7,8),true,(129817/1000000)⟩, ⟨areaIndex (1,7,8),true,(51209/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[50, 22, 78, 43, 16, 17],⟨areaIndex (3,4,7),false,(6843/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[51, 1, 78, 33, 82, 74, 42],⟨areaIndex (3,8,9),true,(52491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[8, 69, 78, 80, 21, 105],⟨areaIndex (0,2,7),true,(104203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[9, 70, 79, 81, 85, 10],⟨areaIndex (2,3,7),true,(170773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 71, 80, 82, 84, 36],⟨areaIndex (2,4,7),true,(39/250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 72, 81, 83, 86, 46, 3],⟨areaIndex (3,7,9),true,(107261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[54, 35, 21, 84, 116, 114, 112],⟨areaIndex (0,1,7),true,(113893/1000000)⟩⟩, .regular ⟨.polynomial 31,[18, 74],⟨areaIndex (1,3,5),true,(175567/250000)⟩⟩,
   .regular ⟨.polynomial 32,[84, 18],⟨areaIndex (2,3,5),true,(729667/1000000)⟩⟩, .regular ⟨.polynomial 33,[85, 22],⟨areaIndex (2,4,5),true,(175531/250000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 45, 98],⟨areaIndex (0,1,3),true,(62633/200000)⟩⟩, .regular ⟨.polynomial 35,[8, 46, 7],⟨areaIndex (0,2,3),true,(5957/15625)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(5957/15625)⟩, ⟨areaIndex (0,1,3),true,(62633/200000)⟩, ⟨areaIndex (2,4,5),true,(175531/250000)⟩,
   ⟨areaIndex (2,3,5),true,(729667/1000000)⟩, ⟨areaIndex (1,3,5),true,(175567/250000)⟩, ⟨areaIndex (0,1,7),true,(113893/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(107261/1000000)⟩, ⟨areaIndex (2,4,7),true,(39/250)⟩, ⟨areaIndex (2,3,7),true,(170773/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(104203/1000000)⟩, ⟨areaIndex (3,8,9),true,(52491/500000)⟩, ⟨areaIndex (3,4,7),false,(6843/25000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[9, 21, 88],⟨areaIndex (0,2,8),true,(315041/1000000)⟩⟩, .regular ⟨.polynomial 37,[46, 17, 85],⟨areaIndex (0,3,5),true,(173823/500000)⟩⟩,
   .regular ⟨.polynomial 38,[107, 100, 9],⟨areaIndex (1,2,4),true,(171/500)⟩⟩, .regular ⟨.polynomial 39,[103, 101, 29],⟨areaIndex (1,3,4),true,(311397/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[47, 18, 16],⟨areaIndex (1,4,5),true,(218847/500000)⟩⟩, .regular ⟨.polynomial 41,[95, 32, 46],⟨areaIndex (2,5,9),true,(16861/50000)⟩⟩,
   .regular ⟨.polynomial 3,[128, 8, 37, 3, 80],⟨areaIndex (1,2,5),true,(23387/125000)⟩⟩, .regular ⟨.polynomial 42,[38, 95, 6, 97, 25],⟨areaIndex (0,2,7),true,(110787/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[103, 2, 101, 10, 38],⟨areaIndex (2,4,9),true,(58011/500000)⟩⟩, .regular ⟨.polynomial 44,[12, 97, 28, 99, 27],⟨areaIndex (2,3,7),true,(17729/100000)⟩⟩,
   .regular ⟨.polynomial 4,[12, 98, 54, 100, 28],⟨areaIndex (2,4,7),true,(39371/250000)⟩⟩, .regular ⟨.polynomial 45,[12, 98, 9, 7, 78],⟨areaIndex (0,3,4),true,(17343/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(17343/125000)⟩, ⟨areaIndex (2,4,7),true,(39371/250000)⟩, ⟨areaIndex (2,3,7),true,(17729/100000)⟩,
   ⟨areaIndex (2,4,9),true,(58011/500000)⟩, ⟨areaIndex (0,2,7),true,(110787/1000000)⟩, ⟨areaIndex (1,2,5),true,(23387/125000)⟩,
   ⟨areaIndex (2,5,9),true,(16861/50000)⟩, ⟨areaIndex (1,4,5),true,(218847/500000)⟩, ⟨areaIndex (1,3,4),true,(311397/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(171/500)⟩, ⟨areaIndex (0,3,5),true,(173823/500000)⟩, ⟨areaIndex (0,2,8),true,(315041/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[12, 97, 0, 105, 40],⟨areaIndex (0,3,9),true,(39509/250000)⟩⟩, .regular ⟨.polynomial 6,[16, 98, 106, 100, 41],⟨areaIndex (3,5,9),true,(125013/500000)⟩⟩,
   .regular ⟨.polynomial 47,[16, 99, 5, 101, 42],⟨areaIndex (4,5,9),true,(62163/250000)⟩⟩, .regular ⟨.polynomial 48,[46, 99, 13, 104, 45],⟨areaIndex (0,5,8),true,(34203/250000)⟩⟩,
   .regular ⟨.polynomial 8,[9, 100, 20, 105, 46],⟨areaIndex (1,5,8),true,(117603/500000)⟩⟩, .regular ⟨.polynomial 9,[19, 101, 106, 104, 47],⟨areaIndex (4,5,8),true,(503/5000)⟩⟩,
   .regular ⟨.polynomial 49,[118, 7, 116, 8, 29],⟨areaIndex (1,2,7),true,(113743/1000000)⟩⟩, .regular ⟨.polynomial 50,[109, 62, 107, 14, 108, 117, 88],⟨areaIndex (5,7,8),true,(99493/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[105, 1, 11, 120, 113, 118, 48],⟨areaIndex (1,7,9),true,(19619/200000)⟩⟩, .regular ⟨.polynomial 13,[24, 44, 105, 2, 110, 121, 34],⟨areaIndex (1,5,7),true,(41591/200000)⟩⟩,
   .regular ⟨.polynomial 14,[10, 111, 108, 53, 132, 25, 84],⟨areaIndex (0,3,8),true,(151619/1000000)⟩⟩, .regular ⟨.polynomial 52,[29, 54, 131, 26, 10, 113, 83],⟨areaIndex (0,3,7),true,(6873/50000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(6873/50000)⟩, ⟨areaIndex (0,3,8),true,(151619/1000000)⟩, ⟨areaIndex (1,5,7),true,(41591/200000)⟩,
   ⟨areaIndex (1,7,9),true,(19619/200000)⟩, ⟨areaIndex (5,7,8),true,(99493/1000000)⟩, ⟨areaIndex (1,2,7),true,(113743/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(503/5000)⟩, ⟨areaIndex (1,5,8),true,(117603/500000)⟩, ⟨areaIndex (0,5,8),true,(34203/250000)⟩,
   ⟨areaIndex (4,5,9),true,(62163/250000)⟩, ⟨areaIndex (3,5,9),true,(125013/500000)⟩, ⟨areaIndex (0,3,9),true,(39509/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 53,[28, 112, 108, 5, 48, 114, 44],⟨areaIndex (2,3,7),true,(188097/1000000)⟩⟩, .regular ⟨.polynomial 15,[142, 109, 135, 28, 24, 112, 97],⟨areaIndex (2,4,8),true,(167439/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[29, 134, 24, 53, 57, 32, 101],⟨areaIndex (5,7,9),true,(80081/500000)⟩⟩, .regular ⟨.polynomial 19,[32, 3, 127],⟨areaIndex (0,1,3),true,(344353/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[20, 49, 116],⟨areaIndex (0,2,8),true,(2573/8000)⟩⟩, .regular ⟨.polynomial 56,[21, 137, 56],⟨areaIndex (0,2,9),true,(79813/250000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 14, 114],⟨areaIndex (0,3,5),true,(381431/1000000)⟩⟩, .regular ⟨.polynomial 21,[141, 15, 13],⟨areaIndex (0,4,5),true,(82603/250000)⟩⟩,
   .regular ⟨.polynomial 57,[13, 55, 120],⟨areaIndex (1,2,8),true,(309161/1000000)⟩⟩, .regular ⟨.polynomial 58,[123, 121, 13],⟨areaIndex (2,5,8),true,(285493/1000000)⟩⟩,
   .support 59 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [1, 49] ⟨areaIndex (1,2,3),true,(67839/500000)⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (0,2,5),true,(82603/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(82603/250000)⟩, ⟨areaIndex (1,2,3),true,(67839/500000)⟩, ⟨areaIndex (2,5,8),true,(285493/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(309161/1000000)⟩, ⟨areaIndex (0,4,5),true,(82603/250000)⟩, ⟨areaIndex (0,3,5),true,(381431/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(79813/250000)⟩, ⟨areaIndex (0,2,8),true,(2573/8000)⟩, ⟨areaIndex (0,1,3),true,(344353/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(80081/500000)⟩, ⟨areaIndex (2,4,8),true,(167439/1000000)⟩, ⟨areaIndex (2,3,7),true,(188097/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 29,[39],⟨areaIndex (3,4,5),false,(270333/1000000)⟩⟩, .regular ⟨.polynomial 30,[39],⟨areaIndex (2,3,4),false,(74469/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[116, 138, 14, 43, 8, 141, 131],⟨areaIndex (2,7,9),true,(120327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[115, 18, 147, 44, 27, 35, 124],⟨areaIndex (3,4,7),true,(3291/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[115, 15, 16, 32, 150, 14, 126],⟨areaIndex (4,7,8),true,(104769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[114, 2, 149, 33, 10, 44, 27],⟨areaIndex (3,5,7),true,(340141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[115, 3, 150, 34, 10, 44, 27],⟨areaIndex (4,5,7),true,(326227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[114, 25, 27, 153, 15, 39, 47],⟨areaIndex (1,3,8),true,(362519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[115, 26, 28, 154, 49, 142, 22],⟨areaIndex (1,7,8),true,(109487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[116, 27, 29, 155, 21, 5, 3],⟨areaIndex (3,7,8),true,(31477/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[115, 35, 144, 27, 63, 17, 156],⟨areaIndex (0,7,8),true,(26569/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[114, 131, 30, 3, 114],⟨areaIndex (1,5,8),false,(133663/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(133663/250000)⟩, ⟨areaIndex (0,7,8),true,(26569/200000)⟩, ⟨areaIndex (3,7,8),true,(31477/200000)⟩,
   ⟨areaIndex (1,7,8),true,(109487/1000000)⟩, ⟨areaIndex (1,3,8),true,(362519/1000000)⟩, ⟨areaIndex (4,5,7),true,(326227/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(340141/1000000)⟩, ⟨areaIndex (4,7,8),true,(104769/1000000)⟩, ⟨areaIndex (3,4,7),true,(3291/25000)⟩,
   ⟨areaIndex (2,7,9),true,(120327/1000000)⟩, ⟨areaIndex (2,3,4),false,(74469/250000)⟩, ⟨areaIndex (3,4,5),false,(270333/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[115, 132, 31, 4, 13, 51],⟨areaIndex (2,3,8),true,(279887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[116, 133, 32, 5, 42, 79],⟨areaIndex (2,5,8),false,(472171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,4,5, true⟩,[117, 134, 33, 6, 116, 13],⟨areaIndex (4,5,8),false,(413621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[81, 9, 141, 26, 173, 23, 171],⟨areaIndex (0,1,7),true,(29693/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[82, 136, 18, 3, 174, 24, 172],⟨areaIndex (0,1,8),true,(172117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[83, 137, 19, 4, 17, 22],⟨areaIndex (0,5,8),true,(7697/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[84, 138, 20, 5, 19, 121],⟨areaIndex (1,3,8),false,(563059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[85, 139, 21, 6, 85],⟨areaIndex (2,3,8),false,(528507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[86, 140, 22, 7, 18, 19],⟨areaIndex (3,4,8),false,(6113/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[87, 141, 23, 8, 59, 144],⟨areaIndex (4,5,8),true,(50633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[120, 15, 148, 47, 20, 21],⟨areaIndex (3,4,7),false,(65383/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[121, 1, 25, 33, 152, 144, 45],⟨areaIndex (3,8,9),true,(15353/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(15353/125000)⟩, ⟨areaIndex (3,4,7),false,(65383/250000)⟩, ⟨areaIndex (4,5,8),true,(50633/500000)⟩,
   ⟨areaIndex (3,4,8),false,(6113/31250)⟩, ⟨areaIndex (2,3,8),false,(528507/1000000)⟩, ⟨areaIndex (1,3,8),false,(563059/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(7697/50000)⟩, ⟨areaIndex (0,1,8),true,(172117/1000000)⟩, ⟨areaIndex (0,1,7),true,(29693/250000)⟩,
   ⟨areaIndex (4,5,8),false,(413621/1000000)⟩, ⟨areaIndex (2,5,8),false,(472171/1000000)⟩, ⟨areaIndex (2,3,8),true,(279887/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[10, 40, 148, 150, 24, 31],⟨areaIndex (0,2,7),true,(64213/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[11, 41, 149, 151, 64, 12],⟨areaIndex (2,3,7),true,(49711/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[12, 42, 150, 152, 64, 36],⟨areaIndex (2,4,7),true,(171271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[13, 43, 151, 153, 156, 49, 3],⟨areaIndex (3,7,9),true,(64901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[14, 44, 152, 154, 126, 13],⟨areaIndex (4,5,7),false,(61577/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[0, 45, 24, 7, 150, 51, 1],⟨areaIndex (3,8,9),true,(125769/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[21, 46],⟨areaIndex (1,3,5),true,(71583/100000)⟩⟩, .regular ⟨.polynomial 32,[155, 21],⟨areaIndex (2,3,5),true,(151447/200000)⟩⟩,
   .regular ⟨.polynomial 33,[156, 27],⟨areaIndex (2,4,5),true,(704619/1000000)⟩⟩, .regular ⟨.polynomial 34,[17, 45, 169],⟨areaIndex (0,1,3),true,(21827/62500)⟩⟩,
   .regular ⟨.polynomial 35,[9, 46, 8],⟨areaIndex (0,2,3),true,(46473/100000)⟩⟩, .regular ⟨.polynomial 36,[10, 24, 159],⟨areaIndex (0,2,8),true,(354271/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(354271/1000000)⟩, ⟨areaIndex (0,2,3),true,(46473/100000)⟩, ⟨areaIndex (0,1,3),true,(21827/62500)⟩,
   ⟨areaIndex (2,4,5),true,(704619/1000000)⟩, ⟨areaIndex (2,3,5),true,(151447/200000)⟩, ⟨areaIndex (1,3,5),true,(71583/100000)⟩,
   ⟨areaIndex (3,8,9),true,(125769/1000000)⟩, ⟨areaIndex (4,5,7),false,(61577/100000)⟩, ⟨areaIndex (3,7,9),true,(64901/500000)⟩,
   ⟨areaIndex (2,4,7),true,(171271/1000000)⟩, ⟨areaIndex (2,3,7),true,(49711/250000)⟩, ⟨areaIndex (0,2,7),true,(64213/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 37,[49, 18, 156],⟨areaIndex (0,3,5),true,(398559/1000000)⟩⟩, .regular ⟨.polynomial 38,[54, 171, 10],⟨areaIndex (1,2,4),true,(189007/500000)⟩⟩,
   .regular ⟨.polynomial 60,[55, 29, 162],⟨areaIndex (1,2,8),true,(31623/100000)⟩⟩, .regular ⟨.polynomial 39,[175, 173, 35],⟨areaIndex (1,3,4),true,(7941/25000)⟩⟩,
   .regular ⟨.polynomial 41,[166, 37, 49],⟨areaIndex (2,5,9),true,(373489/1000000)⟩⟩, .regular ⟨.polynomial 61,[161, 31, 57],⟨areaIndex (3,5,7),true,(174939/500000)⟩⟩,
   .regular ⟨.polynomial 3,[200, 9, 42, 4, 152],⟨areaIndex (1,2,5),true,(21601/100000)⟩⟩, .regular ⟨.polynomial 42,[43, 167, 7, 169, 29],⟨areaIndex (0,2,7),true,(16857/125000)⟩⟩,
   .regular ⟨.polynomial 43,[175, 3, 173, 11, 110],⟨areaIndex (2,4,9),true,(121013/1000000)⟩⟩, .regular ⟨.polynomial 44,[13, 169, 32, 171, 31],⟨areaIndex (2,3,7),true,(102137/500000)⟩⟩,
   .regular ⟨.polynomial 4,[13, 170, 56, 172, 32],⟨areaIndex (2,4,7),true,(85881/500000)⟩⟩, .regular ⟨.polynomial 45,[13, 170, 10, 7, 150],⟨areaIndex (0,3,4),true,(10041/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(10041/62500)⟩, ⟨areaIndex (2,4,7),true,(85881/500000)⟩, ⟨areaIndex (2,3,7),true,(102137/500000)⟩,
   ⟨areaIndex (2,4,9),true,(121013/1000000)⟩, ⟨areaIndex (0,2,7),true,(16857/125000)⟩, ⟨areaIndex (1,2,5),true,(21601/100000)⟩,
   ⟨areaIndex (3,5,7),true,(174939/500000)⟩, ⟨areaIndex (2,5,9),true,(373489/1000000)⟩, ⟨areaIndex (1,3,4),true,(7941/25000)⟩,
   ⟨areaIndex (1,2,8),true,(31623/100000)⟩, ⟨areaIndex (1,2,4),true,(189007/500000)⟩, ⟨areaIndex (0,3,5),true,(398559/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 46,[13, 169, 0, 177, 46],⟨areaIndex (0,3,9),true,(48813/250000)⟩⟩, .regular ⟨.polynomial 6,[17, 170, 178, 172, 47],⟨areaIndex (3,5,9),true,(66363/250000)⟩⟩,
   .regular ⟨.polynomial 47,[17, 171, 5, 173, 48],⟨areaIndex (4,5,9),true,(25777/100000)⟩⟩, .regular ⟨.polynomial 62,[51, 9, 14, 177, 117],⟨areaIndex (0,5,7),true,(42081/250000)⟩⟩,
   .regular ⟨.polynomial 48,[52, 172, 15, 54, 118],⟨areaIndex (0,5,8),true,(159331/1000000)⟩⟩, .regular ⟨.polynomial 9,[20, 173, 55, 176, 119],⟨areaIndex (4,5,8),true,(101521/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[190, 7, 188, 8, 31],⟨areaIndex (1,2,7),true,(133717/1000000)⟩⟩, .regular ⟨.polynomial 63,[191, 48, 189, 13, 32],⟨areaIndex (1,5,7),true,(12021/50000)⟩⟩,
   .regular ⟨.polynomial 64,[17, 176, 48, 58, 36],⟨areaIndex (1,5,8),true,(125737/500000)⟩⟩, .regular ⟨.polynomial 65,[183, 70, 181, 20, 59, 69, 168],⟨areaIndex (5,7,8),true,(103987/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[26, 202, 8, 14, 187, 6, 154],⟨areaIndex (0,3,7),true,(36801/250000)⟩⟩, .regular ⟨.polynomial 51,[180, 4, 14, 195, 188, 193, 57],⟨areaIndex (1,7,9),true,(27141/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(27141/250000)⟩, ⟨areaIndex (0,3,7),true,(36801/250000)⟩, ⟨areaIndex (5,7,8),true,(103987/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(125737/500000)⟩, ⟨areaIndex (1,5,7),true,(12021/50000)⟩, ⟨areaIndex (1,2,7),true,(133717/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(101521/1000000)⟩, ⟨areaIndex (0,5,8),true,(159331/1000000)⟩, ⟨areaIndex (0,5,7),true,(42081/250000)⟩,
   ⟨areaIndex (4,5,9),true,(25777/100000)⟩, ⟨areaIndex (3,5,9),true,(66363/250000)⟩, ⟨areaIndex (0,3,9),true,(48813/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 66,[12, 186, 56, 60, 1, 27, 126],⟨areaIndex (0,4,7),true,(89393/500000)⟩⟩, .regular ⟨.polynomial 14,[13, 63, 183, 61, 207, 29, 159],⟨areaIndex (0,3,8),true,(83383/500000)⟩⟩,
   .regular ⟨.polynomial 52,[34, 62, 206, 30, 13, 188, 158],⟨areaIndex (0,3,7),true,(158793/1000000)⟩⟩, .regular ⟨.polynomial 53,[32, 187, 183, 8, 55, 189, 51],⟨areaIndex (2,3,7),true,(13177/62500)⟩⟩,
   .regular ⟨.polynomial 15,[217, 184, 210, 32, 28, 187, 172],⟨areaIndex (2,4,8),true,(174497/1000000)⟩⟩, .regular ⟨.polynomial 16,[31, 11, 34, 211, 221, 187, 173],⟨areaIndex (1,4,8),true,(31437/250000)⟩⟩,
   .regular ⟨.polynomial 54,[34, 210, 29, 63, 66, 38, 177],⟨areaIndex (5,7,9),true,(92743/500000)⟩⟩, .regular ⟨.polynomial 19,[51, 4, 203],⟨areaIndex (0,1,3),true,(74113/200000)⟩⟩,
   .regular ⟨.polynomial 55,[24, 57, 192],⟨areaIndex (0,2,8),true,(360701/1000000)⟩⟩, .regular ⟨.polynomial 56,[25, 213, 66],⟨areaIndex (0,2,9),true,(348183/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[8, 17, 190],⟨areaIndex (0,3,5),true,(419097/1000000)⟩⟩, .regular ⟨.polynomial 21,[217, 18, 17],⟨areaIndex (0,4,5),true,(88463/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(88463/250000)⟩, ⟨areaIndex (0,3,5),true,(419097/1000000)⟩, ⟨areaIndex (0,2,9),true,(348183/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(360701/1000000)⟩, ⟨areaIndex (0,1,3),true,(74113/200000)⟩, ⟨areaIndex (5,7,9),true,(92743/500000)⟩,
   ⟨areaIndex (1,4,8),true,(31437/250000)⟩, ⟨areaIndex (2,4,8),true,(174497/1000000)⟩, ⟨areaIndex (2,3,7),true,(13177/62500)⟩,
   ⟨areaIndex (0,3,7),true,(158793/1000000)⟩, ⟨areaIndex (0,3,8),true,(83383/500000)⟩, ⟨areaIndex (0,4,7),true,(89393/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 22,[17, 206, 25],⟨areaIndex (1,2,4),true,(398479/1000000)⟩⟩, .regular ⟨.polynomial 67,[54, 7, 52],⟨areaIndex (1,3,4),false,(632927/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[200, 198, 16],⟨areaIndex (2,5,8),true,(289987/1000000)⟩⟩, .support 27 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [2, 1] ⟨areaIndex (1,2,3),true,(151941/1000000)⟩,
   .regular ⟨.polynomial 28,[4],⟨areaIndex (0,2,5),true,(88463/250000)⟩⟩, .regular ⟨.polynomial 29,[45],⟨areaIndex (3,4,5),false,(48553/200000)⟩⟩,
   .regular ⟨.polynomial 30,[45],⟨areaIndex (2,3,4),false,(295381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[193, 215, 16, 63, 9, 218, 208],⟨areaIndex (2,7,9),true,(123821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[192, 20, 224, 64, 32, 40, 201],⟨areaIndex (3,4,7),true,(68499/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[193, 21, 225, 65, 19, 73, 51],⟨areaIndex (3,7,8),true,(41753/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[193, 18, 19, 38, 228, 17, 204],⟨areaIndex (4,7,8),true,(26971/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[192, 3, 227, 39, 12, 51, 33],⟨areaIndex (3,5,7),true,(362043/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(362043/1000000)⟩, ⟨areaIndex (4,7,8),true,(26971/250000)⟩, ⟨areaIndex (3,7,8),true,(41753/250000)⟩,
   ⟨areaIndex (3,4,7),true,(68499/500000)⟩, ⟨areaIndex (2,7,9),true,(123821/1000000)⟩, ⟨areaIndex (2,3,4),false,(295381/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(48553/200000)⟩, ⟨areaIndex (0,2,5),true,(88463/250000)⟩, ⟨areaIndex (1,2,3),true,(151941/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(289987/1000000)⟩, ⟨areaIndex (1,3,4),false,(632927/1000000)⟩, ⟨areaIndex (1,2,4),true,(398479/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[193, 4, 228, 40, 12, 51, 33],⟨areaIndex (4,5,7),true,(337497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[192, 31, 32, 231, 17, 45, 54],⟨areaIndex (1,3,8),true,(372291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[193, 32, 33, 232, 70, 220, 30],⟨areaIndex (1,7,8),true,(114041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[192, 40, 221, 32, 70, 18, 233],⟨areaIndex (0,7,8),true,(71301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[191, 208, 31, 2, 191],⟨areaIndex (1,5,8),false,(6561/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[192, 209, 32, 3, 13, 57],⟨areaIndex (2,3,8),true,(298981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[193, 210, 33, 4, 47, 156],⟨areaIndex (2,5,8),false,(57563/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[157, 7, 217, 27, 249, 23, 247],⟨areaIndex (0,1,7),true,(6073/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[158, 8, 218, 28, 13, 14],⟨areaIndex (3,4,7),false,(3951/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[159, 213, 18, 3, 251, 25, 249],⟨areaIndex (0,1,8),true,(181743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[160, 214, 19, 4, 17, 23],⟨areaIndex (0,5,8),true,(42569/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[161, 215, 20, 5, 161],⟨areaIndex (2,3,8),false,(524013/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(524013/1000000)⟩, ⟨areaIndex (0,5,8),true,(42569/250000)⟩, ⟨areaIndex (0,1,8),true,(181743/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(3951/15625)⟩, ⟨areaIndex (0,1,7),true,(6073/50000)⟩, ⟨areaIndex (2,5,8),false,(57563/125000)⟩,
   ⟨areaIndex (2,3,8),true,(298981/1000000)⟩, ⟨areaIndex (1,5,8),false,(6561/12500)⟩, ⟨areaIndex (0,7,8),true,(71301/500000)⟩,
   ⟨areaIndex (1,7,8),true,(114041/1000000)⟩, ⟨areaIndex (1,3,8),true,(372291/1000000)⟩, ⟨areaIndex (4,5,7),true,(337497/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[162, 216, 21, 6, 63, 219],⟨areaIndex (4,5,8),true,(50991/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, true⟩,[163, 217, 22, 7, 195, 19],⟨areaIndex (4,5,8),false,(77347/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[196, 1, 23, 33, 227, 219, 48],⟨areaIndex (3,8,9),true,(63567/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[8, 41, 223, 225, 22, 30],⟨areaIndex (0,2,7),true,(28861/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[9, 42, 224, 226, 68, 10],⟨areaIndex (2,3,7),true,(42661/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 43, 225, 227, 68, 36],⟨areaIndex (2,4,7),true,(177539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 44, 226, 228, 231, 52, 3],⟨areaIndex (3,7,9),true,(421/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[12, 45, 227, 229, 201, 5],⟨areaIndex (4,5,7),false,(301803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[0, 46, 21, 7, 225, 54, 1],⟨areaIndex (3,8,9),true,(130871/1000000)⟩⟩, .regular ⟨.polynomial 31,[18, 47],⟨areaIndex (1,3,5),true,(362439/500000)⟩⟩,
   .regular ⟨.polynomial 32,[230, 24],⟨areaIndex (2,3,5),true,(383431/500000)⟩⟩, .regular ⟨.polynomial 33,[231, 24],⟨areaIndex (2,4,5),true,(353867/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(353867/500000)⟩, ⟨areaIndex (2,3,5),true,(383431/500000)⟩, ⟨areaIndex (1,3,5),true,(362439/500000)⟩,
   ⟨areaIndex (3,8,9),true,(130871/1000000)⟩, ⟨areaIndex (4,5,7),false,(301803/500000)⟩, ⟨areaIndex (3,7,9),true,(421/3125)⟩,
   ⟨areaIndex (2,4,7),true,(177539/1000000)⟩, ⟨areaIndex (2,3,7),true,(42661/200000)⟩, ⟨areaIndex (0,2,7),true,(28861/200000)⟩,
   ⟨areaIndex (3,8,9),true,(63567/500000)⟩, ⟨areaIndex (4,5,8),false,(77347/200000)⟩, ⟨areaIndex (4,5,8),true,(50991/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 34,[16, 45, 244],⟨areaIndex (0,1,3),true,(373253/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 46, 8],⟨areaIndex (0,2,3),true,(516403/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 22, 234],⟨areaIndex (0,2,8),true,(379907/1000000)⟩⟩, .regular ⟨.polynomial 37,[49, 16, 231],⟨areaIndex (0,3,5),true,(215021/500000)⟩⟩,
   .regular ⟨.polynomial 38,[57, 246, 10],⟨areaIndex (1,2,4),true,(12633/31250)⟩⟩, .regular ⟨.polynomial 60,[58, 26, 237],⟨areaIndex (1,2,8),true,(170379/500000)⟩⟩,
   .regular ⟨.polynomial 39,[250, 248, 33],⟨areaIndex (1,3,4),true,(161499/500000)⟩⟩, .regular ⟨.polynomial 68,[251, 28, 33],⟨areaIndex (1,3,8),true,(374053/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[182, 15, 242],⟨areaIndex (3,5,7),false,(120139/200000)⟩⟩, .regular ⟨.polynomial 41,[243, 37, 50],⟨areaIndex (2,5,9),true,(402307/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[238, 36, 60],⟨areaIndex (3,5,7),true,(363999/1000000)⟩⟩, .regular ⟨.polynomial 3,[277, 11, 42, 6, 229],⟨areaIndex (1,2,5),true,(236923/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(236923/1000000)⟩, ⟨areaIndex (3,5,7),true,(363999/1000000)⟩, ⟨areaIndex (2,5,9),true,(402307/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(120139/200000)⟩, ⟨areaIndex (1,3,8),true,(374053/1000000)⟩, ⟨areaIndex (1,3,4),true,(161499/500000)⟩,
   ⟨areaIndex (1,2,8),true,(170379/500000)⟩, ⟨areaIndex (1,2,4),true,(12633/31250)⟩, ⟨areaIndex (0,3,5),true,(215021/500000)⟩,
   ⟨areaIndex (0,2,8),true,(379907/1000000)⟩, ⟨areaIndex (0,2,3),true,(516403/1000000)⟩, ⟨areaIndex (0,1,3),true,(373253/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 42,[43, 244, 9, 246, 29],⟨areaIndex (0,2,7),true,(18523/125000)⟩⟩, .regular ⟨.polynomial 43,[252, 3, 250, 13, 187],⟨areaIndex (2,4,9),true,(25019/200000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 246, 32, 248, 31],⟨areaIndex (2,3,7),true,(215249/1000000)⟩⟩, .regular ⟨.polynomial 4,[15, 247, 58, 249, 32],⟨areaIndex (2,4,7),true,(22271/125000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 247, 12, 9, 227],⟨areaIndex (0,3,4),true,(87669/500000)⟩⟩, .regular ⟨.polynomial 46,[15, 246, 0, 254, 46],⟨areaIndex (0,3,9),true,(3403/15625)⟩⟩,
   .regular ⟨.polynomial 70,[232, 48, 229, 47, 19],⟨areaIndex (1,3,4),false,(120219/200000)⟩⟩, .regular ⟨.polynomial 6,[20, 248, 256, 250, 48],⟨areaIndex (3,5,9),true,(10829/40000)⟩⟩,
   .regular ⟨.polynomial 47,[20, 249, 6, 251, 49],⟨areaIndex (4,5,9),true,(131107/500000)⟩⟩, .regular ⟨.polynomial 48,[52, 249, 17, 54, 195],⟨areaIndex (0,5,8),true,(6951/40000)⟩⟩,
   .regular ⟨.polynomial 9,[22, 250, 55, 253, 196],⟨areaIndex (4,5,8),true,(51151/500000)⟩⟩, .regular ⟨.polynomial 71,[68, 265, 70, 267, 38],⟨areaIndex (0,1,7),true,(124157/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(124157/1000000)⟩, ⟨areaIndex (4,5,8),true,(51151/500000)⟩, ⟨areaIndex (0,5,8),true,(6951/40000)⟩,
   ⟨areaIndex (4,5,9),true,(131107/500000)⟩, ⟨areaIndex (3,5,9),true,(10829/40000)⟩, ⟨areaIndex (1,3,4),false,(120219/200000)⟩,
   ⟨areaIndex (0,3,9),true,(3403/15625)⟩, ⟨areaIndex (0,3,4),true,(87669/500000)⟩, ⟨areaIndex (2,4,7),true,(22271/125000)⟩,
   ⟨areaIndex (2,3,7),true,(215249/1000000)⟩, ⟨areaIndex (2,4,9),true,(25019/200000)⟩, ⟨areaIndex (0,2,7),true,(18523/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 49,[268, 8, 266, 9, 39],⟨areaIndex (1,2,7),true,(144693/1000000)⟩⟩, .regular ⟨.polynomial 63,[269, 48, 267, 14, 40],⟨areaIndex (1,5,7),true,(129/500)⟩⟩,
   .regular ⟨.polynomial 64,[20, 254, 18, 59, 38],⟨areaIndex (1,5,8),true,(66869/250000)⟩⟩, .regular ⟨.polynomial 65,[261, 73, 259, 23, 60, 72, 246],⟨areaIndex (5,7,8),true,(116801/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[257, 3, 14, 272, 265, 270, 57],⟨areaIndex (1,7,9),true,(57111/500000)⟩⟩, .regular ⟨.polynomial 66,[12, 263, 56, 60, 74, 29, 203],⟨areaIndex (0,4,7),true,(48833/250000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 63, 260, 61, 284, 31, 236],⟨areaIndex (0,3,8),true,(175903/1000000)⟩⟩, .regular ⟨.polynomial 52,[36, 62, 283, 32, 13, 265, 235],⟨areaIndex (0,3,7),true,(168183/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[34, 264, 260, 7, 24, 266, 51],⟨areaIndex (2,3,7),true,(220349/1000000)⟩⟩, .regular ⟨.polynomial 72,[17, 261, 58, 34, 265, 264, 24],⟨areaIndex (2,4,8),true,(179709/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[35, 286, 30, 62, 65, 39, 253],⟨areaIndex (5,7,9),true,(99051/500000)⟩⟩, .regular ⟨.polynomial 19,[11, 3, 279],⟨areaIndex (0,1,3),true,(19267/50000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(19267/50000)⟩, ⟨areaIndex (5,7,9),true,(99051/500000)⟩, ⟨areaIndex (2,4,8),true,(179709/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(220349/1000000)⟩, ⟨areaIndex (0,3,7),true,(168183/1000000)⟩, ⟨areaIndex (0,3,8),true,(175903/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(48833/250000)⟩, ⟨areaIndex (1,7,9),true,(57111/500000)⟩, ⟨areaIndex (5,7,8),true,(116801/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(66869/250000)⟩, ⟨areaIndex (1,5,7),true,(129/500)⟩, ⟨areaIndex (1,2,7),true,(144693/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 55,[23, 56, 268],⟨areaIndex (0,2,8),true,(191893/500000)⟩⟩, .regular ⟨.polynomial 56,[24, 289, 65],⟨areaIndex (0,2,9),true,(73001/200000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 16, 266],⟨areaIndex (0,3,5),true,(221339/500000)⟩⟩, .regular ⟨.polynomial 21,[293, 17, 16],⟨areaIndex (0,4,5),true,(369077/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 282, 24],⟨areaIndex (1,2,4),true,(415861/1000000)⟩⟩, .regular ⟨.polynomial 73,[33, 14, 269],⟨areaIndex (1,3,5),true,(734529/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[276, 274, 14],⟨areaIndex (2,5,8),true,(302801/1000000)⟩⟩, .regular ⟨.polynomial 74,[277, 71, 8],⟨areaIndex (2,5,9),true,(414923/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[272, 70, 16],⟨areaIndex (3,5,7),true,(376813/1000000)⟩⟩, .support 27 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [4, 26] ⟨areaIndex (1,2,3),true,(171509/1000000)⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (0,2,5),true,(369077/1000000)⟩⟩, .regular ⟨.polynomial 29,[48],⟨areaIndex (3,4,5),false,(116569/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116569/500000)⟩, ⟨areaIndex (0,2,5),true,(369077/1000000)⟩, ⟨areaIndex (1,2,3),true,(171509/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(376813/1000000)⟩, ⟨areaIndex (2,5,9),true,(414923/1000000)⟩, ⟨areaIndex (2,5,8),true,(302801/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(734529/1000000)⟩, ⟨areaIndex (1,2,4),true,(415861/1000000)⟩, ⟨areaIndex (0,4,5),true,(369077/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(221339/500000)⟩, ⟨areaIndex (0,2,9),true,(73001/200000)⟩, ⟨areaIndex (0,2,8),true,(191893/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 30,[48],⟨areaIndex (2,3,4),false,(146133/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[271, 293, 17, 25, 11, 296, 286],⟨areaIndex (2,7,9),true,(125853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[270, 21, 302, 26, 33, 43, 279],⟨areaIndex (3,4,7),true,(17623/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[271, 22, 303, 27, 20, 43, 54],⟨areaIndex (3,7,8),true,(87063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[271, 19, 20, 39, 306, 18, 282],⟨areaIndex (4,7,8),true,(27443/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[270, 3, 305, 40, 13, 53, 32],⟨areaIndex (4,5,7),true,(43009/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[269, 31, 32, 308, 18, 47, 12],⟨areaIndex (1,3,8),true,(380543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[270, 32, 33, 309, 31, 297, 29],⟨areaIndex (1,7,8),true,(29221/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[269, 40, 298, 31, 70, 19, 310],⟨areaIndex (0,7,8),true,(18529/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[268, 285, 30, 2, 268],⟨areaIndex (1,5,8),false,(129157/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[269, 286, 31, 3, 12, 59],⟨areaIndex (2,3,8),true,(310829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[270, 287, 32, 4, 47, 233],⟨areaIndex (2,5,8),false,(450981/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(450981/1000000)⟩, ⟨areaIndex (2,3,8),true,(310829/1000000)⟩, ⟨areaIndex (1,5,8),false,(129157/250000)⟩,
   ⟨areaIndex (0,7,8),true,(18529/125000)⟩, ⟨areaIndex (1,7,8),true,(29221/250000)⟩, ⟨areaIndex (1,3,8),true,(380543/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(43009/125000)⟩, ⟨areaIndex (4,7,8),true,(27443/250000)⟩, ⟨areaIndex (3,7,8),true,(87063/500000)⟩,
   ⟨areaIndex (3,4,7),true,(17623/125000)⟩, ⟨areaIndex (2,7,9),true,(125853/1000000)⟩, ⟨areaIndex (2,3,4),false,(146133/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[271, 288, 33, 5, 307, 297, 16],⟨areaIndex (2,8,9),true,(216721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[235, 16, 295, 28, 12, 13],⟨areaIndex (3,4,7),false,(123967/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[236, 290, 19, 3, 328, 26, 326],⟨areaIndex (0,1,8),true,(190597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[237, 291, 20, 4, 16, 24],⟨areaIndex (0,5,8),true,(185631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[238, 292, 21, 5, 18, 275],⟨areaIndex (1,3,8),false,(54049/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[239, 293, 22, 6, 53, 23],⟨areaIndex (1,5,8),true,(134757/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[240, 294, 23, 7, 240],⟨areaIndex (2,3,8),false,(511199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[241, 295, 24, 8, 18, 19],⟨areaIndex (3,4,8),false,(174431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[242, 296, 25, 9, 68, 299],⟨areaIndex (4,5,8),true,(1619/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, true⟩,[243, 297, 26, 10, 275, 21],⟨areaIndex (4,5,8),false,(18149/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[10, 42, 302, 304, 23, 33],⟨areaIndex (0,2,7),true,(155253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[11, 43, 303, 305, 72, 12],⟨areaIndex (2,3,7),true,(111119/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(111119/500000)⟩, ⟨areaIndex (0,2,7),true,(155253/1000000)⟩, ⟨areaIndex (4,5,8),false,(18149/50000)⟩,
   ⟨areaIndex (4,5,8),true,(1619/15625)⟩, ⟨areaIndex (3,4,8),false,(174431/1000000)⟩, ⟨areaIndex (2,3,8),false,(511199/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(134757/500000)⟩, ⟨areaIndex (1,3,8),false,(54049/100000)⟩, ⟨areaIndex (0,5,8),true,(185631/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(190597/1000000)⟩, ⟨areaIndex (3,4,7),false,(123967/500000)⟩, ⟨areaIndex (2,8,9),true,(216721/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[12, 44, 304, 306, 72, 38],⟨areaIndex (2,4,7),true,(36601/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[13, 45, 305, 307, 29, 12],⟨areaIndex (2,7,9),true,(26051/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[14, 46, 306, 308, 311, 54, 77],⟨areaIndex (3,7,9),true,(137459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[15, 47, 307, 309, 281, 5],⟨areaIndex (4,5,7),false,(296419/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[0, 48, 23, 7, 305, 56, 1],⟨areaIndex (3,8,9),true,(66839/500000)⟩⟩, .regular ⟨.polynomial 32,[309, 25],⟨areaIndex (2,3,5),true,(96747/125000)⟩⟩,
   .regular ⟨.polynomial 33,[310, 25],⟨areaIndex (2,4,5),true,(354811/500000)⟩⟩, .regular ⟨.polynomial 35,[8, 47, 7],⟨areaIndex (0,2,3),true,(272837/500000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 23, 312],⟨areaIndex (0,2,8),true,(79297/200000)⟩⟩, .regular ⟨.polynomial 37,[50, 17, 309],⟨areaIndex (0,3,5),true,(227267/500000)⟩⟩,
   .regular ⟨.polynomial 38,[57, 324, 9],⟨areaIndex (1,2,4),true,(210349/500000)⟩⟩, .regular ⟨.polynomial 60,[58, 27, 315],⟨areaIndex (1,2,8),true,(354577/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(354577/1000000)⟩, ⟨areaIndex (1,2,4),true,(210349/500000)⟩, ⟨areaIndex (0,3,5),true,(227267/500000)⟩,
   ⟨areaIndex (0,2,8),true,(79297/200000)⟩, ⟨areaIndex (0,2,3),true,(272837/500000)⟩, ⟨areaIndex (2,4,5),true,(354811/500000)⟩,
   ⟨areaIndex (2,3,5),true,(96747/125000)⟩, ⟨areaIndex (3,8,9),true,(66839/500000)⟩, ⟨areaIndex (4,5,7),false,(296419/500000)⟩,
   ⟨areaIndex (3,7,9),true,(137459/1000000)⟩, ⟨areaIndex (2,7,9),true,(26051/200000)⟩, ⟨areaIndex (2,4,7),true,(36601/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 39,[328, 326, 33],⟨areaIndex (1,3,4),true,(40873/125000)⟩⟩, .regular ⟨.polynomial 75,[30, 19, 313],⟨areaIndex (1,3,5),true,(743057/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[330, 30, 34],⟨areaIndex (1,3,8),true,(38401/100000)⟩⟩, .regular ⟨.polynomial 69,[261, 15, 321],⟨areaIndex (3,5,7),false,(295881/500000)⟩⟩,
   .regular ⟨.polynomial 41,[322, 14, 53],⟨areaIndex (2,5,9),true,(421357/1000000)⟩⟩, .regular ⟨.polynomial 61,[317, 37, 61],⟨areaIndex (3,5,7),true,(383927/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[356, 11, 43, 7, 308],⟨areaIndex (1,2,5),true,(250987/1000000)⟩⟩, .regular ⟨.polynomial 42,[44, 323, 10, 325, 31],⟨areaIndex (0,2,7),true,(157871/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[331, 3, 329, 13, 266],⟨areaIndex (2,4,9),true,(3993/31250)⟩⟩, .regular ⟨.polynomial 44,[15, 325, 34, 327, 33],⟨areaIndex (2,3,7),true,(44741/200000)⟩⟩,
   .regular ⟨.polynomial 4,[15, 326, 60, 328, 34],⟨areaIndex (2,4,7),true,(36679/200000)⟩⟩, .regular ⟨.polynomial 76,[329, 34, 6, 327, 35],⟨areaIndex (2,7,9),true,(65791/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(65791/500000)⟩, ⟨areaIndex (2,4,7),true,(36679/200000)⟩, ⟨areaIndex (2,3,7),true,(44741/200000)⟩,
   ⟨areaIndex (2,4,9),true,(3993/31250)⟩, ⟨areaIndex (0,2,7),true,(157871/1000000)⟩, ⟨areaIndex (1,2,5),true,(250987/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(383927/1000000)⟩, ⟨areaIndex (2,5,9),true,(421357/1000000)⟩, ⟨areaIndex (3,5,7),false,(295881/500000)⟩,
   ⟨areaIndex (1,3,8),true,(38401/100000)⟩, ⟨areaIndex (1,3,5),true,(743057/1000000)⟩, ⟨areaIndex (1,3,4),true,(40873/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 45,[60, 327, 14, 11, 307],⟨areaIndex (0,3,4),true,(186293/1000000)⟩⟩, .regular ⟨.polynomial 46,[17, 326, 0, 334, 48],⟨areaIndex (0,3,9),true,(116457/500000)⟩⟩,
   .regular ⟨.polynomial 6,[20, 327, 335, 329, 49],⟨areaIndex (3,5,9),true,(137937/500000)⟩⟩, .regular ⟨.polynomial 47,[20, 328, 6, 330, 50],⟨areaIndex (4,5,9),true,(133231/500000)⟩⟩,
   .regular ⟨.polynomial 48,[53, 328, 18, 57, 274],⟨areaIndex (0,5,8),true,(189589/1000000)⟩⟩, .regular ⟨.polynomial 9,[22, 329, 58, 332, 275],⟨areaIndex (4,5,8),true,(103809/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[70, 344, 72, 346, 40],⟨areaIndex (0,1,7),true,(68177/500000)⟩⟩, .regular ⟨.polynomial 49,[347, 8, 345, 9, 41],⟨areaIndex (1,2,7),true,(152703/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[348, 50, 346, 14, 42],⟨areaIndex (1,5,7),true,(17067/62500)⟩⟩, .regular ⟨.polynomial 64,[21, 333, 18, 62, 38],⟨areaIndex (1,5,8),true,(291969/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[340, 75, 338, 24, 63, 74, 325],⟨areaIndex (5,7,8),true,(15751/125000)⟩⟩, .regular ⟨.polynomial 51,[336, 3, 14, 351, 344, 349, 58],⟨areaIndex (1,7,9),true,(59421/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(59421/500000)⟩, ⟨areaIndex (5,7,8),true,(15751/125000)⟩, ⟨areaIndex (1,5,8),true,(291969/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(17067/62500)⟩, ⟨areaIndex (1,2,7),true,(152703/1000000)⟩, ⟨areaIndex (0,1,7),true,(68177/500000)⟩,
   ⟨areaIndex (4,5,8),true,(103809/1000000)⟩, ⟨areaIndex (0,5,8),true,(189589/1000000)⟩, ⟨areaIndex (4,5,9),true,(133231/500000)⟩,
   ⟨areaIndex (3,5,9),true,(137937/500000)⟩, ⟨areaIndex (0,3,9),true,(116457/500000)⟩, ⟨areaIndex (0,3,4),true,(186293/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 66,[11, 342, 57, 61, 76, 29, 282],⟨areaIndex (0,4,7),true,(104027/500000)⟩⟩, .regular ⟨.polynomial 14,[12, 66, 339, 62, 363, 31, 315],⟨areaIndex (0,3,8),true,(184571/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[35, 63, 362, 32, 12, 344, 314],⟨areaIndex (0,3,7),true,(8719/50000)⟩⟩, .regular ⟨.polynomial 53,[25, 343, 339, 7, 24, 345, 53],⟨areaIndex (2,3,7),true,(1843/8000)⟩⟩,
   .regular ⟨.polynomial 72,[17, 340, 59, 34, 344, 343, 24],⟨areaIndex (2,4,8),true,(18701/100000)⟩⟩, .regular ⟨.polynomial 16,[77, 11, 27, 367, 377, 343, 329],⟨areaIndex (1,4,8),true,(133791/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[36, 366, 32, 18, 67, 39, 333],⟨areaIndex (5,7,9),true,(20993/100000)⟩⟩, .regular ⟨.polynomial 19,[12, 4, 359],⟨areaIndex (0,1,3),true,(201867/500000)⟩⟩,
   .regular ⟨.polynomial 55,[24, 59, 348],⟨areaIndex (0,2,8),true,(399103/1000000)⟩⟩, .regular ⟨.polynomial 20,[7, 16, 345],⟨areaIndex (0,3,5),true,(11679/25000)⟩⟩,
   .regular ⟨.polynomial 21,[372, 17, 16],⟨areaIndex (0,4,5),true,(193199/500000)⟩⟩, .regular ⟨.polynomial 22,[15, 361, 24],⟨areaIndex (1,2,4),true,(214549/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(214549/500000)⟩, ⟨areaIndex (0,4,5),true,(193199/500000)⟩, ⟨areaIndex (0,3,5),true,(11679/25000)⟩,
   ⟨areaIndex (0,2,8),true,(399103/1000000)⟩, ⟨areaIndex (0,1,3),true,(201867/500000)⟩, ⟨areaIndex (5,7,9),true,(20993/100000)⟩,
   ⟨areaIndex (1,4,8),true,(133791/1000000)⟩, ⟨areaIndex (2,4,8),true,(18701/100000)⟩, ⟨areaIndex (2,3,7),true,(1843/8000)⟩,
   ⟨areaIndex (0,3,7),true,(8719/50000)⟩, ⟨areaIndex (0,3,8),true,(184571/1000000)⟩, ⟨areaIndex (0,4,7),true,(104027/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 67,[55, 6, 52],⟨areaIndex (1,3,4),false,(58113/100000)⟩⟩, .regular ⟨.polynomial 73,[34, 15, 349],⟨areaIndex (1,3,5),true,(768979/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[356, 354, 15],⟨areaIndex (2,5,8),true,(39001/125000)⟩⟩, .regular ⟨.polynomial 74,[357, 27, 8],⟨areaIndex (2,5,9),true,(27157/62500)⟩⟩,
   .regular ⟨.polynomial 24,[352, 72, 17],⟨areaIndex (3,5,7),true,(196567/500000)⟩⟩, .support 27 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [5, 4] ⟨areaIndex (1,2,3),true,(92671/500000)⟩,
   .regular ⟨.polynomial 28,[7],⟨areaIndex (0,2,5),true,(193199/500000)⟩⟩, .regular ⟨.polynomial 29,[49],⟨areaIndex (3,4,5),false,(28253/125000)⟩⟩,
   .regular ⟨.polynomial 30,[49],⟨areaIndex (2,3,4),false,(145189/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[349, 21, 381, 26, 32, 44, 358],⟨areaIndex (3,4,7),true,(144183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[350, 22, 382, 27, 20, 43, 53],⟨areaIndex (3,7,8),true,(89689/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[350, 19, 20, 39, 385, 18, 361],⟨areaIndex (4,7,8),true,(22371/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(22371/200000)⟩, ⟨areaIndex (3,7,8),true,(89689/500000)⟩, ⟨areaIndex (3,4,7),true,(144183/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(145189/500000)⟩, ⟨areaIndex (3,4,5),false,(28253/125000)⟩, ⟨areaIndex (0,2,5),true,(193199/500000)⟩,
   ⟨areaIndex (1,2,3),true,(92671/500000)⟩, ⟨areaIndex (3,5,7),true,(196567/500000)⟩, ⟨areaIndex (2,5,9),true,(27157/62500)⟩,
   ⟨areaIndex (2,5,8),true,(39001/125000)⟩, ⟨areaIndex (1,3,5),true,(768979/1000000)⟩, ⟨areaIndex (1,3,4),false,(58113/100000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[349, 36, 384, 40, 13, 53, 32],⟨areaIndex (4,5,7),true,(351471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[348, 31, 32, 387, 17, 48, 11],⟨areaIndex (1,3,8),true,(390229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[349, 32, 33, 388, 31, 376, 29],⟨areaIndex (1,7,8),true,(120383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[348, 40, 377, 31, 72, 18, 389],⟨areaIndex (0,7,8),true,(152759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[347, 364, 30, 2, 347],⟨areaIndex (1,5,8),false,(253471/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[348, 365, 31, 3, 11, 59],⟨areaIndex (2,3,8),true,(161217/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[349, 366, 32, 4, 47, 312],⟨areaIndex (2,5,8),false,(440787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[350, 367, 33, 5, 386, 376, 15],⟨areaIndex (2,8,9),true,(22759/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,4,5, true⟩,[351, 368, 34, 6, 350, 12],⟨areaIndex (4,5,8),false,(85211/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[315, 16, 375, 29, 12, 13],⟨areaIndex (3,4,7),false,(244259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[316, 370, 19, 4, 408, 26, 406],⟨areaIndex (0,1,8),true,(49973/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[317, 371, 20, 5, 16, 25],⟨areaIndex (0,5,8),true,(100161/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(100161/500000)⟩, ⟨areaIndex (0,1,8),true,(49973/250000)⟩, ⟨areaIndex (3,4,7),false,(244259/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(85211/250000)⟩, ⟨areaIndex (2,8,9),true,(22759/100000)⟩, ⟨areaIndex (2,5,8),false,(440787/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(161217/500000)⟩, ⟨areaIndex (1,5,8),false,(253471/500000)⟩, ⟨areaIndex (0,7,8),true,(152759/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(120383/1000000)⟩, ⟨areaIndex (1,3,8),true,(390229/1000000)⟩, ⟨areaIndex (4,5,7),true,(351471/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[318, 372, 21, 6, 18, 355],⟨areaIndex (1,3,8),false,(26451/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[319, 373, 22, 7, 319],⟨areaIndex (2,3,8),false,(62749/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[320, 374, 23, 8, 17, 18],⟨areaIndex (3,4,8),false,(167611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[321, 375, 24, 9, 321],⟨areaIndex (3,5,8),false,(136279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[322, 376, 25, 10, 69, 379],⟨areaIndex (4,5,8),true,(104753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[10, 42, 381, 383, 22, 32],⟨areaIndex (0,2,7),true,(165729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[11, 43, 382, 384, 72, 12],⟨areaIndex (2,3,7),true,(231327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[12, 44, 383, 385, 72, 38],⟨areaIndex (2,4,7),true,(189177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[13, 45, 384, 386, 28, 12],⟨areaIndex (2,7,9),true,(69847/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[14, 46, 385, 387, 327, 5],⟨areaIndex (3,5,7),false,(581777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[15, 47, 386, 388, 391, 55, 77],⟨areaIndex (3,7,9),true,(70083/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[16, 48, 387, 389, 361, 14],⟨areaIndex (4,5,7),false,(58149/100000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(58149/100000)⟩, ⟨areaIndex (3,7,9),true,(70083/500000)⟩, ⟨areaIndex (3,5,7),false,(581777/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(69847/500000)⟩, ⟨areaIndex (2,4,7),true,(189177/1000000)⟩, ⟨areaIndex (2,3,7),true,(231327/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(165729/1000000)⟩, ⟨areaIndex (4,5,8),true,(104753/1000000)⟩, ⟨areaIndex (3,5,8),false,(136279/500000)⟩,
   ⟨areaIndex (3,4,8),false,(167611/1000000)⟩, ⟨areaIndex (2,3,8),false,(62749/125000)⟩, ⟨areaIndex (1,3,8),false,(26451/50000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[0, 49, 24, 7, 385, 57, 1],⟨areaIndex (3,8,9),true,(68337/500000)⟩⟩, .regular ⟨.polynomial 32,[389, 26],⟨areaIndex (2,3,5),true,(194807/250000)⟩⟩,
   .regular ⟨.polynomial 33,[390, 26],⟨areaIndex (2,4,5),true,(142341/200000)⟩⟩, .regular ⟨.polynomial 35,[9, 48, 8],⟨areaIndex (0,2,3),true,(142859/250000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 24, 392],⟨areaIndex (0,2,8),true,(12859/31250)⟩⟩, .regular ⟨.polynomial 37,[51, 17, 389],⟨areaIndex (0,3,5),true,(477893/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[58, 404, 10],⟨areaIndex (1,2,4),true,(1359/3125)⟩⟩, .regular ⟨.polynomial 60,[59, 28, 395],⟨areaIndex (1,2,8),true,(183043/500000)⟩⟩,
   .regular ⟨.polynomial 39,[408, 406, 34],⟨areaIndex (1,3,4),true,(330183/1000000)⟩⟩, .regular ⟨.polynomial 75,[31, 59, 393],⟨areaIndex (1,3,5),true,(387599/500000)⟩⟩,
   .regular ⟨.polynomial 68,[410, 31, 35],⟨areaIndex (1,3,8),true,(392761/1000000)⟩⟩, .regular ⟨.polynomial 41,[401, 14, 52],⟨areaIndex (2,5,9),true,(6916/15625)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(6916/15625)⟩, ⟨areaIndex (1,3,8),true,(392761/1000000)⟩, ⟨areaIndex (1,3,5),true,(387599/500000)⟩,
   ⟨areaIndex (1,3,4),true,(330183/1000000)⟩, ⟨areaIndex (1,2,8),true,(183043/500000)⟩, ⟨areaIndex (1,2,4),true,(1359/3125)⟩,
   ⟨areaIndex (0,3,5),true,(477893/1000000)⟩, ⟨areaIndex (0,2,8),true,(12859/31250)⟩, ⟨areaIndex (0,2,3),true,(142859/250000)⟩,
   ⟨areaIndex (2,4,5),true,(142341/200000)⟩, ⟨areaIndex (2,3,5),true,(194807/250000)⟩, ⟨areaIndex (3,8,9),true,(68337/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 61,[396, 37, 61],⟨areaIndex (3,5,7),true,(199193/500000)⟩⟩, .regular ⟨.polynomial 3,[435, 10, 42, 6, 387],⟨areaIndex (1,2,5),true,(265689/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[43, 402, 9, 404, 31],⟨areaIndex (0,2,7),true,(84171/500000)⟩⟩, .regular ⟨.polynomial 43,[410, 3, 408, 12, 345],⟨areaIndex (2,4,9),true,(65383/500000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 404, 34, 406, 33],⟨areaIndex (2,3,7),true,(46487/200000)⟩⟩, .regular ⟨.polynomial 4,[14, 405, 60, 407, 34],⟨areaIndex (2,4,7),true,(11851/62500)⟩⟩,
   .regular ⟨.polynomial 76,[408, 34, 6, 406, 35],⟨areaIndex (2,7,9),true,(28281/200000)⟩⟩, .regular ⟨.polynomial 45,[59, 406, 13, 10, 386],⟨areaIndex (0,3,4),true,(98639/500000)⟩⟩,
   .regular ⟨.polynomial 46,[16, 405, 0, 413, 47],⟨areaIndex (0,3,9),true,(246197/1000000)⟩⟩, .regular ⟨.polynomial 6,[19, 406, 414, 408, 48],⟨areaIndex (3,5,9),true,(5587/20000)⟩⟩,
   .regular ⟨.polynomial 47,[19, 407, 6, 409, 49],⟨areaIndex (4,5,9),true,(13491/50000)⟩⟩, .regular ⟨.polynomial 48,[52, 407, 17, 56, 353],⟨areaIndex (0,5,8),true,(102007/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(102007/500000)⟩, ⟨areaIndex (4,5,9),true,(13491/50000)⟩, ⟨areaIndex (3,5,9),true,(5587/20000)⟩,
   ⟨areaIndex (0,3,9),true,(246197/1000000)⟩, ⟨areaIndex (0,3,4),true,(98639/500000)⟩, ⟨areaIndex (2,7,9),true,(28281/200000)⟩,
   ⟨areaIndex (2,4,7),true,(11851/62500)⟩, ⟨areaIndex (2,3,7),true,(46487/200000)⟩, ⟨areaIndex (2,4,9),true,(65383/500000)⟩,
   ⟨areaIndex (0,2,7),true,(84171/500000)⟩, ⟨areaIndex (1,2,5),true,(265689/1000000)⟩, ⟨areaIndex (3,5,7),true,(199193/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 9,[21, 408, 57, 411, 354],⟨areaIndex (4,5,8),true,(104967/1000000)⟩⟩, .regular ⟨.polynomial 71,[70, 423, 72, 425, 39],⟨areaIndex (0,1,7),true,(145609/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[426, 8, 424, 9, 40],⟨areaIndex (1,2,7),true,(160693/1000000)⟩⟩, .regular ⟨.polynomial 63,[427, 50, 425, 14, 41],⟨areaIndex (1,5,7),true,(285503/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[20, 412, 17, 61, 38],⟨areaIndex (1,5,8),true,(155969/500000)⟩⟩, .regular ⟨.polynomial 65,[419, 75, 417, 23, 62, 74, 404],⟨areaIndex (5,7,8),true,(133439/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[8, 3, 18, 430, 423, 2, 360],⟨areaIndex (1,7,9),true,(124151/1000000)⟩⟩, .regular ⟨.polynomial 66,[11, 421, 57, 60, 76, 28, 361],⟨areaIndex (0,4,7),true,(43697/200000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 65, 418, 61, 442, 30, 394],⟨areaIndex (0,3,8),true,(38557/200000)⟩⟩, .regular ⟨.polynomial 78,[78, 66, 58, 62, 0, 423, 363],⟨areaIndex (0,7,8),true,(39043/250000)⟩⟩,
   .regular ⟨.polynomial 52,[35, 63, 442, 32, 13, 424, 394],⟨areaIndex (0,3,7),true,(180601/1000000)⟩⟩, .regular ⟨.polynomial 53,[25, 423, 419, 8, 24, 425, 54],⟨areaIndex (2,3,7),true,(48749/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(48749/200000)⟩, ⟨areaIndex (0,3,7),true,(180601/1000000)⟩, ⟨areaIndex (0,7,8),true,(39043/250000)⟩,
   ⟨areaIndex (0,3,8),true,(38557/200000)⟩, ⟨areaIndex (0,4,7),true,(43697/200000)⟩, ⟨areaIndex (1,7,9),true,(124151/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(133439/1000000)⟩, ⟨areaIndex (1,5,8),true,(155969/500000)⟩, ⟨areaIndex (1,5,7),true,(285503/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(160693/1000000)⟩, ⟨areaIndex (0,1,7),true,(145609/1000000)⟩, ⟨areaIndex (4,5,8),true,(104967/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 72,[18, 420, 60, 34, 424, 423, 38],⟨areaIndex (2,4,8),true,(38999/200000)⟩⟩, .regular ⟨.polynomial 16,[77, 12, 27, 447, 457, 423, 409],⟨areaIndex (1,4,8),true,(8743/62500)⟩⟩,
   .regular ⟨.polynomial 54,[36, 446, 32, 19, 67, 39, 413],⟨areaIndex (5,7,9),true,(27921/125000)⟩⟩, .regular ⟨.polynomial 19,[13, 4, 439],⟨areaIndex (0,1,3),true,(41921/100000)⟩⟩,
   .regular ⟨.polynomial 55,[25, 6, 428],⟨areaIndex (0,2,8),true,(208757/500000)⟩⟩, .regular ⟨.polynomial 20,[8, 17, 425],⟨areaIndex (0,3,5),true,(489799/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[452, 18, 17],⟨areaIndex (0,4,5),true,(401981/1000000)⟩⟩, .regular ⟨.polynomial 22,[16, 441, 25],⟨areaIndex (1,2,4),true,(443309/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[55, 6, 53],⟨areaIndex (1,3,4),false,(556743/1000000)⟩⟩, .regular ⟨.polynomial 73,[34, 16, 429],⟨areaIndex (1,3,5),true,(797699/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[376, 10, 436],⟨areaIndex (3,5,7),false,(114051/200000)⟩⟩, .regular ⟨.polynomial 58,[437, 435, 17],⟨areaIndex (2,5,8),true,(319439/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(319439/1000000)⟩, ⟨areaIndex (3,5,7),false,(114051/200000)⟩, ⟨areaIndex (1,3,5),true,(797699/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(556743/1000000)⟩, ⟨areaIndex (1,2,4),true,(443309/1000000)⟩, ⟨areaIndex (0,4,5),true,(401981/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(489799/1000000)⟩, ⟨areaIndex (0,2,8),true,(208757/500000)⟩, ⟨areaIndex (0,1,3),true,(41921/100000)⟩,
   ⟨areaIndex (5,7,9),true,(27921/125000)⟩, ⟨areaIndex (1,4,8),true,(8743/62500)⟩, ⟨areaIndex (2,4,8),true,(38999/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 74,[438, 29, 9],⟨areaIndex (2,5,9),true,(457773/1000000)⟩⟩, .regular ⟨.polynomial 24,[433, 74, 19],⟨areaIndex (3,5,7),true,(405817/1000000)⟩⟩,
   .support 27 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [6, 5] ⟨areaIndex (1,2,3),true,(3157/15625)⟩, .regular ⟨.polynomial 28,[8],⟨areaIndex (0,2,5),true,(401981/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[50],⟨areaIndex (3,4,5),false,(55193/250000)⟩⟩, .regular ⟨.polynomial 30,[50],⟨areaIndex (2,3,4),false,(57659/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[430, 23, 462, 28, 21, 43, 53],⟨areaIndex (3,7,8),true,(184639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[430, 19, 20, 40, 465, 18, 441],⟨areaIndex (4,7,8),true,(57093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[429, 37, 464, 41, 13, 53, 33],⟨areaIndex (4,5,7),true,(89747/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[428, 32, 33, 467, 17, 48, 11],⟨areaIndex (1,3,8),true,(398263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[429, 33, 34, 468, 32, 456, 30],⟨areaIndex (1,7,8),true,(12319/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[428, 41, 457, 32, 72, 18, 469],⟨areaIndex (0,7,8),true,(7901/50000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(7901/50000)⟩, ⟨areaIndex (1,7,8),true,(12319/100000)⟩, ⟨areaIndex (1,3,8),true,(398263/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(89747/250000)⟩, ⟨areaIndex (4,7,8),true,(57093/500000)⟩, ⟨areaIndex (3,7,8),true,(184639/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(57659/200000)⟩, ⟨areaIndex (3,4,5),false,(55193/250000)⟩, ⟨areaIndex (0,2,5),true,(401981/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(3157/15625)⟩, ⟨areaIndex (3,5,7),true,(405817/1000000)⟩, ⟨areaIndex (2,5,9),true,(457773/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[427, 444, 31, 2, 427],⟨areaIndex (1,5,8),false,(124727/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[428, 445, 32, 3, 10, 59],⟨areaIndex (2,3,8),true,(66479/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[429, 446, 33, 4, 48, 392],⟨areaIndex (2,5,8),false,(432047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[430, 447, 34, 5, 466, 456, 14],⟨areaIndex (2,8,9),true,(239717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,4,5, true⟩,[431, 448, 35, 6, 430, 11],⟨areaIndex (4,5,8),false,(9963/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[430, 26, 34, 37, 56, 452, 450],⟨areaIndex (3,4,7),true,(5913/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[396, 16, 456, 30, 12, 13],⟨areaIndex (3,4,7),false,(240589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[397, 451, 19, 5, 15, 25],⟨areaIndex (0,5,8),true,(213721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[398, 452, 20, 6, 17, 435],⟨areaIndex (1,3,8),false,(103839/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[399, 453, 21, 7, 399],⟨areaIndex (2,3,8),false,(494561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[400, 454, 22, 8, 16, 17],⟨areaIndex (3,4,8),false,(81007/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[401, 455, 23, 9, 68, 458],⟨areaIndex (4,5,8),true,(105729/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(105729/1000000)⟩, ⟨areaIndex (3,4,8),false,(81007/500000)⟩, ⟨areaIndex (2,3,8),false,(494561/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(103839/200000)⟩, ⟨areaIndex (0,5,8),true,(213721/1000000)⟩, ⟨areaIndex (3,4,7),false,(240589/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(5913/40000)⟩, ⟨areaIndex (4,5,8),false,(9963/31250)⟩, ⟨areaIndex (2,8,9),true,(239717/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(432047/1000000)⟩, ⟨areaIndex (2,3,8),true,(66479/200000)⟩, ⟨areaIndex (1,5,8),false,(124727/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[9, 42, 460, 462, 20, 31],⟨areaIndex (0,2,7),true,(176399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,3, false⟩,[10, 43, 461, 463, 448, 31, 40],⟨areaIndex (0,3,7),false,(348207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[11, 44, 462, 464, 71, 37],⟨areaIndex (2,4,7),true,(195171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[12, 45, 463, 465, 26, 11],⟨areaIndex (2,7,9),true,(150137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[13, 46, 464, 466, 469, 54, 75],⟨areaIndex (3,7,9),true,(142513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[14, 47, 465, 467, 439, 12],⟨areaIndex (4,5,7),false,(570677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[0, 48, 22, 6, 463, 56, 1],⟨areaIndex (3,8,9),true,(139459/1000000)⟩⟩, .regular ⟨.polynomial 32,[467, 24],⟨areaIndex (2,3,5),true,(784489/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[468, 24],⟨areaIndex (2,4,5),true,(178509/250000)⟩⟩, .regular ⟨.polynomial 35,[8, 46, 45],⟨areaIndex (0,2,3),true,(120149/200000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 22, 470],⟨areaIndex (0,2,8),true,(427419/1000000)⟩⟩, .regular ⟨.polynomial 37,[50, 15, 467],⟨areaIndex (0,3,5),true,(249753/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(249753/500000)⟩, ⟨areaIndex (0,2,8),true,(427419/1000000)⟩, ⟨areaIndex (0,2,3),true,(120149/200000)⟩,
   ⟨areaIndex (2,4,5),true,(178509/250000)⟩, ⟨areaIndex (2,3,5),true,(784489/1000000)⟩, ⟨areaIndex (3,8,9),true,(139459/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(570677/1000000)⟩, ⟨areaIndex (3,7,9),true,(142513/1000000)⟩, ⟨areaIndex (2,7,9),true,(150137/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(195171/1000000)⟩, ⟨areaIndex (0,3,7),false,(348207/1000000)⟩, ⟨areaIndex (0,2,7),true,(176399/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 38,[57, 482, 9],⟨areaIndex (1,2,4),true,(14027/31250)⟩⟩, .regular ⟨.polynomial 60,[58, 26, 473],⟨areaIndex (1,2,8),true,(376883/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[486, 484, 20],⟨areaIndex (1,3,4),true,(13353/40000)⟩⟩, .regular ⟨.polynomial 75,[29, 58, 471],⟨areaIndex (1,3,5),true,(803201/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[488, 29, 33],⟨areaIndex (1,3,8),true,(400829/1000000)⟩⟩, .regular ⟨.polynomial 41,[479, 13, 50],⟨areaIndex (2,5,9),true,(93301/200000)⟩⟩,
   .regular ⟨.polynomial 61,[474, 35, 60],⟨areaIndex (3,5,7),true,(205539/500000)⟩⟩, .regular ⟨.polynomial 3,[513, 10, 39, 6, 465],⟨areaIndex (1,2,5),true,(139999/500000)⟩⟩,
   .regular ⟨.polynomial 42,[40, 480, 9, 482, 29],⟨areaIndex (0,2,7),true,(178531/1000000)⟩⟩, .regular ⟨.polynomial 43,[488, 3, 486, 12, 423],⟨areaIndex (2,4,9),true,(134123/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[13, 482, 57, 484, 31],⟨areaIndex (2,4,7),true,(24459/125000)⟩⟩, .regular ⟨.polynomial 76,[485, 31, 5, 483, 32],⟨areaIndex (2,7,9),true,(152017/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(152017/1000000)⟩, ⟨areaIndex (2,4,7),true,(24459/125000)⟩, ⟨areaIndex (2,4,9),true,(134123/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(178531/1000000)⟩, ⟨areaIndex (1,2,5),true,(139999/500000)⟩, ⟨areaIndex (3,5,7),true,(205539/500000)⟩,
   ⟨areaIndex (2,5,9),true,(93301/200000)⟩, ⟨areaIndex (1,3,8),true,(400829/1000000)⟩, ⟨areaIndex (1,3,5),true,(803201/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(13353/40000)⟩, ⟨areaIndex (1,2,8),true,(376883/1000000)⟩, ⟨areaIndex (1,2,4),true,(14027/31250)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 45,[56, 483, 12, 9, 463],⟨areaIndex (0,3,4),true,(6493/31250)⟩⟩, .regular ⟨.polynomial 46,[15, 482, 0, 490, 43],⟨areaIndex (0,3,9),true,(260817/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[18, 483, 491, 485, 44],⟨areaIndex (3,5,9),true,(56613/200000)⟩⟩, .regular ⟨.polynomial 47,[18, 484, 5, 486, 45],⟨areaIndex (4,5,9),true,(68401/250000)⟩⟩,
   .regular ⟨.polynomial 48,[48, 484, 16, 52, 430],⟨areaIndex (0,5,8),true,(217139/1000000)⟩⟩, .regular ⟨.polynomial 9,[20, 485, 53, 488, 431],⟨areaIndex (4,5,8),true,(6623/62500)⟩⟩,
   .regular ⟨.polynomial 71,[67, 500, 70, 502, 35],⟨areaIndex (0,1,7),true,(154267/1000000)⟩⟩, .regular ⟨.polynomial 49,[503, 8, 501, 67, 36],⟨areaIndex (1,2,7),true,(169857/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[504, 47, 502, 13, 37],⟨areaIndex (1,5,7),true,(29767/100000)⟩⟩, .regular ⟨.polynomial 64,[19, 489, 16, 57, 35],⟨areaIndex (1,5,8),true,(41221/125000)⟩⟩,
   .regular ⟨.polynomial 65,[496, 73, 494, 22, 58, 71, 481],⟨areaIndex (5,7,8),true,(70203/500000)⟩⟩, .regular ⟨.polynomial 80,[502, 515, 492, 14, 500, 75, 33],⟨areaIndex (2,4,9),true,(2151/15625)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(2151/15625)⟩, ⟨areaIndex (5,7,8),true,(70203/500000)⟩, ⟨areaIndex (1,5,8),true,(41221/125000)⟩,
   ⟨areaIndex (1,5,7),true,(29767/100000)⟩, ⟨areaIndex (1,2,7),true,(169857/1000000)⟩, ⟨areaIndex (0,1,7),true,(154267/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(6623/62500)⟩, ⟨areaIndex (0,5,8),true,(217139/1000000)⟩, ⟨areaIndex (4,5,9),true,(68401/250000)⟩,
   ⟨areaIndex (3,5,9),true,(56613/200000)⟩, ⟨areaIndex (0,3,9),true,(260817/1000000)⟩, ⟨areaIndex (0,3,4),true,(6493/31250)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 77,[9, 4, 18, 508, 501, 3, 438],⟨areaIndex (1,7,9),true,(26273/200000)⟩⟩, .regular ⟨.polynomial 66,[12, 499, 43, 57, 74, 28, 439],⟨areaIndex (0,4,7),true,(114499/500000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 62, 496, 58, 520, 30, 472],⟨areaIndex (0,3,8),true,(200451/1000000)⟩⟩, .regular ⟨.polynomial 78,[76, 63, 56, 59, 0, 501, 441],⟨areaIndex (0,7,8),true,(165991/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[35, 60, 520, 32, 14, 502, 472],⟨areaIndex (0,3,7),true,(46653/250000)⟩⟩, .regular ⟨.polynomial 53,[25, 501, 497, 9, 24, 503, 52],⟨areaIndex (2,3,7),true,(128051/500000)⟩⟩,
   .regular ⟨.polynomial 72,[19, 498, 58, 34, 502, 501, 67],⟨areaIndex (2,4,8),true,(204161/1000000)⟩⟩, .regular ⟨.polynomial 16,[75, 13, 27, 525, 535, 501, 487],⟨areaIndex (1,4,8),true,(14517/100000)⟩⟩,
   .regular ⟨.polynomial 54,[36, 524, 32, 20, 64, 39, 491],⟨areaIndex (5,7,9),true,(11857/50000)⟩⟩, .regular ⟨.polynomial 19,[14, 4, 517],⟨areaIndex (0,1,3),true,(433879/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[25, 6, 506],⟨areaIndex (0,2,8),true,(218761/500000)⟩⟩, .regular ⟨.polynomial 20,[8, 18, 503],⟨areaIndex (0,3,5),true,(51059/100000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(51059/100000)⟩, ⟨areaIndex (0,2,8),true,(218761/500000)⟩, ⟨areaIndex (0,1,3),true,(433879/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(11857/50000)⟩, ⟨areaIndex (1,4,8),true,(14517/100000)⟩, ⟨areaIndex (2,4,8),true,(204161/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(128051/500000)⟩, ⟨areaIndex (0,3,7),true,(46653/250000)⟩, ⟨areaIndex (0,7,8),true,(165991/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(200451/1000000)⟩, ⟨areaIndex (0,4,7),true,(114499/500000)⟩, ⟨areaIndex (1,7,9),true,(26273/200000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 21,[530, 19, 18],⟨areaIndex (0,4,5),true,(416107/1000000)⟩⟩, .regular ⟨.polynomial 22,[17, 519, 26],⟨areaIndex (1,2,4),true,(458529/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[53, 6, 51],⟨areaIndex (1,3,4),false,(536039/1000000)⟩⟩, .regular ⟨.polynomial 73,[34, 17, 507],⟨areaIndex (1,3,5),true,(823597/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[454, 10, 514],⟨areaIndex (3,5,7),false,(278949/500000)⟩⟩, .regular ⟨.polynomial 58,[515, 513, 18],⟨areaIndex (2,5,8),true,(163203/500000)⟩⟩,
   .regular ⟨.polynomial 74,[516, 30, 9],⟨areaIndex (2,5,9),true,(482157/1000000)⟩⟩, .regular ⟨.polynomial 24,[511, 72, 20],⟨areaIndex (3,5,7),true,(83609/200000)⟩⟩,
   .support 27 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [6, 5] ⟨areaIndex (1,2,3),true,(43653/200000)⟩, .regular ⟨.polynomial 28,[8],⟨areaIndex (0,2,5),true,(416107/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[50],⟨areaIndex (3,4,5),false,(215511/1000000)⟩⟩, .regular ⟨.polynomial 30,[50],⟨areaIndex (2,3,4),false,(71491/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(71491/250000)⟩, ⟨areaIndex (3,4,5),false,(215511/1000000)⟩, ⟨areaIndex (0,2,5),true,(416107/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(43653/200000)⟩, ⟨areaIndex (3,5,7),true,(83609/200000)⟩, ⟨areaIndex (2,5,9),true,(482157/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(163203/500000)⟩, ⟨areaIndex (3,5,7),false,(278949/500000)⟩, ⟨areaIndex (1,3,5),true,(823597/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(536039/1000000)⟩, ⟨areaIndex (1,2,4),true,(458529/1000000)⟩, ⟨areaIndex (0,4,5),true,(416107/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[508, 23, 540, 29, 21, 43, 53],⟨areaIndex (3,7,8),true,(189819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[508, 19, 20, 40, 543, 18, 519],⟨areaIndex (4,7,8),true,(116859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[507, 38, 542, 41, 13, 53, 34],⟨areaIndex (4,5,7),true,(367007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[506, 33, 34, 545, 17, 48, 11],⟨areaIndex (1,3,8),true,(406193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[507, 34, 35, 546, 33, 534, 31],⟨areaIndex (1,7,8),true,(125899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[504, 9, 32, 537, 504],⟨areaIndex (1,5,7),false,(239563/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[505, 522, 32, 2, 505],⟨areaIndex (1,5,8),false,(245489/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[506, 523, 33, 3, 10, 59],⟨areaIndex (2,3,8),true,(342317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[507, 524, 34, 4, 48, 470],⟨areaIndex (2,5,8),false,(423439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[508, 525, 35, 5, 544, 534, 14],⟨areaIndex (2,8,9),true,(126321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[507, 25, 33, 37, 55, 529, 527],⟨areaIndex (3,4,7),true,(1521/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[473, 15, 533, 29, 11, 12],⟨areaIndex (3,4,7),false,(947/4000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(947/4000)⟩, ⟨areaIndex (3,4,7),true,(1521/10000)⟩, ⟨areaIndex (2,8,9),true,(126321/500000)⟩,
   ⟨areaIndex (2,5,8),false,(423439/1000000)⟩, ⟨areaIndex (2,3,8),true,(342317/1000000)⟩, ⟨areaIndex (1,5,8),false,(245489/500000)⟩,
   ⟨areaIndex (1,5,7),false,(239563/500000)⟩, ⟨areaIndex (1,7,8),true,(125899/1000000)⟩, ⟨areaIndex (1,3,8),true,(406193/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(367007/1000000)⟩, ⟨areaIndex (4,7,8),true,(116859/1000000)⟩, ⟨areaIndex (3,7,8),true,(189819/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[474, 528, 18, 4, 14, 24],⟨areaIndex (0,5,8),true,(113207/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[475, 529, 19, 5, 16, 512],⟨areaIndex (1,3,8),false,(254963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[476, 530, 20, 6, 476],⟨areaIndex (2,3,8),false,(243797/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[6, 40, 535, 537, 17, 28],⟨areaIndex (0,2,7),true,(93741/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[7, 41, 536, 538, 522, 27, 558],⟨areaIndex (0,4,7),false,(9563/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[8, 42, 537, 539, 22, 7],⟨areaIndex (2,7,9),true,(20173/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 43, 538, 540, 543, 51, 71],⟨areaIndex (3,7,9),true,(144947/1000000)⟩⟩, .regular ⟨.polynomial 32,[539, 18],⟨areaIndex (2,3,5),true,(789669/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[540, 18],⟨areaIndex (2,4,5),true,(716709/1000000)⟩⟩, .regular ⟨.polynomial 35,[5, 40, 39],⟨areaIndex (0,2,3),true,(157549/250000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 42, 542],⟨areaIndex (0,2,8),true,(446473/1000000)⟩⟩, .regular ⟨.polynomial 37,[44, 10, 539],⟨areaIndex (0,3,5),true,(103973/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(103973/200000)⟩, ⟨areaIndex (0,2,8),true,(446473/1000000)⟩, ⟨areaIndex (0,2,3),true,(157549/250000)⟩,
   ⟨areaIndex (2,4,5),true,(716709/1000000)⟩, ⟨areaIndex (2,3,5),true,(789669/1000000)⟩, ⟨areaIndex (3,7,9),true,(144947/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(20173/125000)⟩, ⟨areaIndex (0,4,7),false,(9563/25000)⟩, ⟨areaIndex (0,2,7),true,(93741/500000)⟩,
   ⟨areaIndex (2,3,8),false,(243797/500000)⟩, ⟨areaIndex (1,3,8),false,(254963/500000)⟩, ⟨areaIndex (0,5,8),true,(113207/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 60,[52, 19, 544],⟨areaIndex (1,2,8),true,(97189/250000)⟩⟩, .regular ⟨.polynomial 39,[557, 555, 14],⟨areaIndex (1,3,4),true,(3381/10000)⟩⟩,
   .regular ⟨.polynomial 75,[22, 52, 542],⟨areaIndex (1,3,5),true,(828961/1000000)⟩⟩, .regular ⟨.polynomial 68,[559, 22, 26],⟨areaIndex (1,3,8),true,(204359/500000)⟩⟩,
   .regular ⟨.polynomial 68,[14, 23, 27],⟨areaIndex (1,3,7),false,(6069/31250)⟩⟩, .regular ⟨.polynomial 41,[551, 11, 44],⟨areaIndex (2,5,9),true,(122881/250000)⟩⟩,
   .regular ⟨.polynomial 61,[546, 29, 55],⟨areaIndex (3,5,7),true,(16929/40000)⟩⟩, .regular ⟨.polynomial 42,[33, 551, 8, 553, 22],⟨areaIndex (0,2,7),true,(23681/125000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 552, 49, 554, 23],⟨areaIndex (2,4,7),true,(809/4000)⟩⟩, .regular ⟨.polynomial 76,[555, 23, 3, 553, 24],⟨areaIndex (2,7,9),true,(163441/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[48, 553, 10, 8, 533],⟨areaIndex (0,3,4),true,(109131/500000)⟩⟩, .regular ⟨.polynomial 46,[13, 552, 0, 560, 35],⟨areaIndex (0,3,9),true,(275931/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(275931/1000000)⟩, ⟨areaIndex (0,3,4),true,(109131/500000)⟩, ⟨areaIndex (2,7,9),true,(163441/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(809/4000)⟩, ⟨areaIndex (0,2,7),true,(23681/125000)⟩, ⟨areaIndex (3,5,7),true,(16929/40000)⟩,
   ⟨areaIndex (2,5,9),true,(122881/250000)⟩, ⟨areaIndex (1,3,7),false,(6069/31250)⟩, ⟨areaIndex (1,3,8),true,(204359/500000)⟩,
   ⟨areaIndex (1,3,5),true,(828961/1000000)⟩, ⟨areaIndex (1,3,4),true,(3381/10000)⟩, ⟨areaIndex (1,2,8),true,(97189/250000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 70,[10, 16, 538, 37, 535],⟨areaIndex (2,3,4),true,(29647/250000)⟩⟩, .regular ⟨.polynomial 5,[40, 553, 9, 17, 536],⟨areaIndex (2,3,8),true,(43307/125000)⟩⟩,
   .regular ⟨.polynomial 6,[18, 555, 563, 557, 38],⟨areaIndex (3,5,9),true,(287057/1000000)⟩⟩, .regular ⟨.polynomial 81,[1, 556, 564, 557, 39],⟨areaIndex (3,8,9),true,(71459/500000)⟩⟩,
   .regular ⟨.polynomial 47,[19, 557, 64, 559, 40],⟨areaIndex (4,5,9),true,(55571/200000)⟩⟩, .regular ⟨.polynomial 48,[43, 557, 17, 47, 503],⟨areaIndex (0,5,8),true,(229751/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[21, 558, 48, 561, 504],⟨areaIndex (4,5,8),true,(26739/250000)⟩⟩, .regular ⟨.polynomial 71,[62, 573, 65, 575, 31],⟨areaIndex (0,1,7),true,(163259/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[576, 11, 574, 62, 32],⟨areaIndex (1,2,7),true,(180049/1000000)⟩⟩, .regular ⟨.polynomial 63,[577, 42, 575, 14, 33],⟨areaIndex (1,5,7),true,(155209/500000)⟩⟩,
   .regular ⟨.polynomial 63,[578, 43, 576, 15, 40],⟨areaIndex (3,4,7),true,(76693/500000)⟩⟩, .regular ⟨.polynomial 64,[22, 563, 19, 53, 32],⟨areaIndex (1,5,8),true,(347753/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(347753/1000000)⟩, ⟨areaIndex (3,4,7),true,(76693/500000)⟩, ⟨areaIndex (1,5,7),true,(155209/500000)⟩,
   ⟨areaIndex (1,2,7),true,(180049/1000000)⟩, ⟨areaIndex (0,1,7),true,(163259/1000000)⟩, ⟨areaIndex (4,5,8),true,(26739/250000)⟩,
   ⟨areaIndex (0,5,8),true,(229751/1000000)⟩, ⟨areaIndex (4,5,9),true,(55571/200000)⟩, ⟨areaIndex (3,8,9),true,(71459/500000)⟩,
   ⟨areaIndex (3,5,9),true,(287057/1000000)⟩, ⟨areaIndex (2,3,8),true,(43307/125000)⟩, ⟨areaIndex (2,3,4),true,(29647/250000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 65,[570, 69, 568, 24, 54, 67, 555],⟨areaIndex (5,7,8),true,(147107/1000000)⟩⟩, .regular ⟨.polynomial 77,[10, 4, 19, 581, 574, 3, 511],⟨areaIndex (1,7,9),true,(139211/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[15, 572, 3, 52, 69, 29, 512],⟨areaIndex (0,4,7),true,(240209/1000000)⟩⟩, .regular ⟨.polynomial 14,[16, 57, 569, 53, 593, 31, 545],⟨areaIndex (0,3,8),true,(52003/250000)⟩⟩,
   .regular ⟨.polynomial 78,[71, 58, 51, 54, 0, 574, 514],⟨areaIndex (0,7,8),true,(175569/1000000)⟩⟩, .regular ⟨.polynomial 52,[34, 55, 593, 33, 17, 575, 545],⟨areaIndex (0,3,7),true,(96273/500000)⟩⟩,
   .regular ⟨.polynomial 53,[27, 574, 570, 9, 26, 576, 47],⟨areaIndex (2,3,7),true,(134271/500000)⟩⟩, .regular ⟨.polynomial 72,[22, 571, 53, 35, 575, 574, 62],⟨areaIndex (2,4,8),true,(214623/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[70, 13, 29, 598, 608, 574, 560],⟨areaIndex (1,4,8),true,(30029/200000)⟩⟩, .regular ⟨.polynomial 82,[18, 1, 27, 575, 582, 14, 519],⟨areaIndex (4,8,9),true,(129291/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[38, 598, 34, 24, 60, 39, 565],⟨areaIndex (5,7,9),true,(50313/200000)⟩⟩, .regular ⟨.polynomial 19,[15, 5, 591],⟨areaIndex (0,1,3),true,(89761/200000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(89761/200000)⟩, ⟨areaIndex (5,7,9),true,(50313/200000)⟩, ⟨areaIndex (4,8,9),true,(129291/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(30029/200000)⟩, ⟨areaIndex (2,4,8),true,(214623/1000000)⟩, ⟨areaIndex (2,3,7),true,(134271/500000)⟩,
   ⟨areaIndex (0,3,7),true,(96273/500000)⟩, ⟨areaIndex (0,7,8),true,(175569/1000000)⟩, ⟨areaIndex (0,3,8),true,(52003/250000)⟩,
   ⟨areaIndex (0,4,7),true,(240209/1000000)⟩, ⟨areaIndex (1,7,9),true,(139211/1000000)⟩, ⟨areaIndex (5,7,8),true,(147107/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 55,[28, 7, 580],⟨areaIndex (0,2,8),true,(458017/1000000)⟩⟩, .regular ⟨.polynomial 20,[9, 19, 577],⟨areaIndex (0,3,5),true,(530763/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[604, 20, 19],⟨areaIndex (0,4,5),true,(429707/1000000)⟩⟩, .regular ⟨.polynomial 83,[18, 34, 8],⟨areaIndex (1,2,3),true,(254383/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[39, 16, 55],⟨areaIndex (1,2,5),true,(31307/100000)⟩⟩, .regular ⟨.polynomial 85,[597, 595, 18],⟨areaIndex (1,3,4),true,(169693/500000)⟩⟩,
   .regular ⟨.polynomial 73,[38, 18, 582],⟨areaIndex (1,3,5),true,(849471/1000000)⟩⟩, .regular ⟨.polynomial 79,[529, 12, 589],⟨areaIndex (3,5,7),false,(272729/500000)⟩⟩,
   .regular ⟨.polynomial 58,[590, 588, 19],⟨areaIndex (2,5,8),true,(333107/1000000)⟩⟩, .regular ⟨.polynomial 74,[591, 35, 10],⟨areaIndex (2,5,9),true,(254003/500000)⟩⟩,
   .regular ⟨.polynomial 24,[586, 69, 21],⟨areaIndex (3,5,7),true,(214963/500000)⟩⟩, .regular ⟨.polynomial 24,[3, 70, 22],⟨areaIndex (3,5,8),false,(52133/250000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(52133/250000)⟩, ⟨areaIndex (3,5,7),true,(214963/500000)⟩, ⟨areaIndex (2,5,9),true,(254003/500000)⟩,
   ⟨areaIndex (2,5,8),true,(333107/1000000)⟩, ⟨areaIndex (3,5,7),false,(272729/500000)⟩, ⟨areaIndex (1,3,5),true,(849471/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(169693/500000)⟩, ⟨areaIndex (1,2,5),true,(31307/100000)⟩, ⟨areaIndex (1,2,3),true,(254383/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(429707/1000000)⟩, ⟨areaIndex (0,3,5),true,(530763/1000000)⟩, ⟨areaIndex (0,2,8),true,(458017/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.support 86 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [60, 55] ⟨areaIndex (0,3,4),false,(378147/1000000)⟩, .regular ⟨.polynomial 28,[10],⟨areaIndex (0,2,5),true,(429707/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[54],⟨areaIndex (3,4,5),false,(210331/1000000)⟩⟩, .regular ⟨.polynomial 30,[38],⟨areaIndex (2,4,5),false,(220353/250000)⟩⟩,
   .regular ⟨.polynomial 30,[55],⟨areaIndex (2,3,4),false,(283291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[585, 27, 617, 33, 25, 49, 37],⟨areaIndex (3,7,8),true,(39111/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[583, 44, 618, 46, 15, 57, 37],⟨areaIndex (4,5,7),true,(375747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[584, 45, 619, 47, 621, 23, 21],⟨areaIndex (4,7,8),true,(961/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[583, 37, 38, 622, 20, 14, 13],⟨areaIndex (1,3,8),true,(415607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[584, 38, 39, 623, 37, 611, 35],⟨areaIndex (1,7,8),true,(16093/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[581, 11, 36, 614, 581],⟨areaIndex (1,5,7),false,(93449/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[582, 599, 35, 2, 582],⟨areaIndex (1,5,8),false,(120391/250000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(120391/250000)⟩, ⟨areaIndex (1,5,7),false,(93449/200000)⟩, ⟨areaIndex (1,7,8),true,(16093/125000)⟩,
   ⟨areaIndex (1,3,8),true,(415607/1000000)⟩, ⟨areaIndex (4,7,8),true,(961/8000)⟩, ⟨areaIndex (4,5,7),true,(375747/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(39111/200000)⟩, ⟨areaIndex (2,3,4),false,(283291/1000000)⟩, ⟨areaIndex (2,4,5),false,(220353/250000)⟩,
   ⟨areaIndex (3,4,5),false,(210331/1000000)⟩, ⟨areaIndex (0,2,5),true,(429707/1000000)⟩, ⟨areaIndex (0,3,4),false,(378147/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[583, 600, 36, 3, 20, 64],⟨areaIndex (2,3,8),true,(177671/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[584, 601, 37, 4, 20, 547],⟨areaIndex (2,5,8),false,(41171/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[585, 602, 38, 5, 621, 611, 16],⟨areaIndex (2,8,9),true,(267191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[584, 28, 37, 41, 21, 606, 604],⟨areaIndex (3,4,7),true,(78571/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[550, 17, 610, 33, 550],⟨areaIndex (2,3,7),false,(192037/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[551, 18, 611, 34, 12, 14],⟨areaIndex (3,4,7),false,(116321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[552, 606, 21, 5, 16, 28],⟨areaIndex (0,5,8),true,(238989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[553, 607, 22, 6, 27, 590],⟨areaIndex (1,3,8),false,(498907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[554, 608, 23, 7, 554],⟨areaIndex (2,3,8),false,(480893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[555, 609, 24, 8, 72, 612],⟨areaIndex (4,5,8),true,(107643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[8, 45, 614, 616, 20, 33],⟨areaIndex (0,2,7),true,(8021/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,3, false⟩,[9, 46, 615, 617, 602, 33, 43],⟨areaIndex (0,3,7),false,(309767/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(309767/1000000)⟩, ⟨areaIndex (0,2,7),true,(8021/40000)⟩, ⟨areaIndex (4,5,8),true,(107643/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(480893/1000000)⟩, ⟨areaIndex (1,3,8),false,(498907/1000000)⟩, ⟨areaIndex (0,5,8),true,(238989/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(116321/500000)⟩, ⟨areaIndex (2,3,7),false,(192037/500000)⟩, ⟨areaIndex (3,4,7),true,(78571/500000)⟩,
   ⟨areaIndex (2,8,9),true,(267191/1000000)⟩, ⟨areaIndex (2,5,8),false,(41171/100000)⟩, ⟨areaIndex (2,3,8),true,(177671/500000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[10, 47, 616, 618, 26, 9],⟨areaIndex (2,7,9),true,(175107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[11, 48, 617, 619, 559, 25],⟨areaIndex (3,5,7),false,(272173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[12, 49, 618, 620, 623, 59, 58],⟨areaIndex (3,7,9),true,(14811/100000)⟩⟩, .regular ⟨.polynomial 32,[619, 21],⟨areaIndex (2,3,5),true,(159081/200000)⟩⟩,
   .regular ⟨.polynomial 33,[620, 20],⟨areaIndex (2,4,5),true,(28799/40000)⟩⟩, .regular ⟨.polynomial 35,[6, 47, 46],⟨areaIndex (0,2,3),true,(661613/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 49, 622],⟨areaIndex (0,2,8),true,(234547/500000)⟩⟩, .regular ⟨.polynomial 37,[51, 12, 619],⟨areaIndex (0,3,5),true,(540001/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[646, 13, 10],⟨areaIndex (0,4,5),true,(27477/62500)⟩⟩, .regular ⟨.polynomial 60,[60, 23, 625],⟨areaIndex (1,2,8),true,(401793/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[638, 636, 18],⟨areaIndex (1,3,4),true,(171571/500000)⟩⟩, .regular ⟨.polynomial 75,[26, 59, 623],⟨areaIndex (1,3,5),true,(21409/25000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(21409/25000)⟩, ⟨areaIndex (1,3,4),true,(171571/500000)⟩, ⟨areaIndex (1,2,8),true,(401793/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(27477/62500)⟩, ⟨areaIndex (0,3,5),true,(540001/1000000)⟩, ⟨areaIndex (0,2,8),true,(234547/500000)⟩,
   ⟨areaIndex (0,2,3),true,(661613/1000000)⟩, ⟨areaIndex (2,4,5),true,(28799/40000)⟩, ⟨areaIndex (2,3,5),true,(159081/200000)⟩,
   ⟨areaIndex (3,7,9),true,(14811/100000)⟩, ⟨areaIndex (3,5,7),false,(272173/500000)⟩, ⟨areaIndex (2,7,9),true,(175107/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 68,[640, 26, 30],⟨areaIndex (1,3,8),true,(417299/1000000)⟩⟩, .regular ⟨.polynomial 68,[17, 27, 31],⟨areaIndex (1,3,7),false,(10913/62500)⟩⟩,
   .regular ⟨.polynomial 40,[53, 62, 16],⟨areaIndex (1,4,5),true,(605541/1000000)⟩⟩, .regular ⟨.polynomial 41,[633, 14, 52],⟨areaIndex (2,5,9),true,(64959/125000)⟩⟩,
   .regular ⟨.polynomial 61,[628, 34, 63],⟨areaIndex (3,5,7),true,(217831/500000)⟩⟩, .regular ⟨.polynomial 88,[53, 2, 665, 6, 612],⟨areaIndex (0,1,4),true,(38337/125000)⟩⟩,
   .regular ⟨.polynomial 42,[40, 634, 11, 636, 28],⟨areaIndex (0,2,7),true,(203027/1000000)⟩⟩, .regular ⟨.polynomial 4,[14, 635, 59, 637, 29],⟨areaIndex (2,4,7),true,(211113/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[638, 29, 4, 636, 30],⟨areaIndex (2,7,9),true,(88871/500000)⟩⟩, .regular ⟨.polynomial 45,[57, 636, 13, 10, 616],⟨areaIndex (0,3,4),true,(229289/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[16, 635, 0, 643, 41],⟨areaIndex (0,3,9),true,(292469/1000000)⟩⟩, .regular ⟨.polynomial 70,[12, 19, 621, 44, 618],⟨areaIndex (2,3,4),true,(128227/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(128227/1000000)⟩, ⟨areaIndex (0,3,9),true,(292469/1000000)⟩, ⟨areaIndex (0,3,4),true,(229289/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(88871/500000)⟩, ⟨areaIndex (2,4,7),true,(211113/1000000)⟩, ⟨areaIndex (0,2,7),true,(203027/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(38337/125000)⟩, ⟨areaIndex (3,5,7),true,(217831/500000)⟩, ⟨areaIndex (2,5,9),true,(64959/125000)⟩,
   ⟨areaIndex (1,4,5),true,(605541/1000000)⟩, ⟨areaIndex (1,3,7),false,(10913/62500)⟩, ⟨areaIndex (1,3,8),true,(417299/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 5,[56, 636, 11, 20, 619],⟨areaIndex (2,3,8),true,(359109/1000000)⟩⟩, .regular ⟨.polynomial 6,[21, 638, 646, 640, 44],⟨areaIndex (3,5,9),true,(291649/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[1, 639, 647, 640, 45],⟨areaIndex (3,8,9),true,(7421/50000)⟩⟩, .regular ⟨.polynomial 89,[9, 641, 665, 16, 50],⟨areaIndex (1,4,8),true,(79909/500000)⟩⟩,
   .regular ⟨.polynomial 48,[50, 640, 20, 55, 586],⟨areaIndex (0,5,8),true,(121191/500000)⟩⟩, .regular ⟨.polynomial 9,[24, 641, 56, 644, 587],⟨areaIndex (4,5,8),true,(53989/500000)⟩⟩,
   .regular ⟨.polynomial 71,[72, 656, 75, 658, 36],⟨areaIndex (0,1,7),true,(43249/250000)⟩⟩, .regular ⟨.polynomial 49,[659, 11, 657, 72, 37],⟨areaIndex (1,2,7),true,(2996/15625)⟩⟩,
   .regular ⟨.polynomial 90,[45, 39, 660, 650, 15],⟨areaIndex (1,2,7),false,(78413/200000)⟩⟩, .regular ⟨.polynomial 63,[661, 50, 659, 16, 39],⟨areaIndex (1,5,7),true,(64873/200000)⟩⟩,
   .regular ⟨.polynomial 63,[662, 51, 660, 17, 47],⟨areaIndex (3,4,7),true,(80751/500000)⟩⟩, .regular ⟨.polynomial 64,[25, 647, 22, 62, 38],⟨areaIndex (1,5,8),true,(366759/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(366759/1000000)⟩, ⟨areaIndex (3,4,7),true,(80751/500000)⟩, ⟨areaIndex (1,5,7),true,(64873/200000)⟩,
   ⟨areaIndex (1,2,7),false,(78413/200000)⟩, ⟨areaIndex (1,2,7),true,(2996/15625)⟩, ⟨areaIndex (0,1,7),true,(43249/250000)⟩,
   ⟨areaIndex (4,5,8),true,(53989/500000)⟩, ⟨areaIndex (0,5,8),true,(121191/500000)⟩, ⟨areaIndex (1,4,8),true,(79909/500000)⟩,
   ⟨areaIndex (3,8,9),true,(7421/50000)⟩, ⟨areaIndex (3,5,9),true,(291649/1000000)⟩, ⟨areaIndex (2,3,8),true,(359109/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 65,[654, 80, 652, 28, 63, 78, 639],⟨areaIndex (5,7,8),true,(76891/500000)⟩⟩, .regular ⟨.polynomial 80,[13, 673, 650, 18, 658, 82, 37],⟨areaIndex (2,4,9),true,(171567/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[35, 686, 674, 26, 15, 4, 631],⟨areaIndex (0,3,7),true,(38969/200000)⟩⟩, .regular ⟨.polynomial 92,[654, 8, 30, 667, 31, 665, 52],⟨areaIndex (0,3,4),true,(114709/500000)⟩⟩,
   .regular ⟨.polynomial 51,[653, 8, 2, 668, 661, 666, 59],⟨areaIndex (1,7,9),true,(149799/1000000)⟩⟩, .regular ⟨.polynomial 66,[1, 659, 6, 63, 2, 36, 599],⟨areaIndex (0,4,7),true,(50941/200000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 69, 656, 64, 680, 38, 62],⟨areaIndex (0,3,8),true,(215967/1000000)⟩⟩, .regular ⟨.polynomial 78,[4, 70, 61, 65, 0, 661, 601],⟨areaIndex (0,7,8),true,(186351/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[41, 66, 680, 40, 21, 662, 632],⟨areaIndex (0,3,7),true,(199071/1000000)⟩⟩, .regular ⟨.polynomial 52,[42, 67, 681, 41, 22, 663, 45],⟨areaIndex (2,5,9),true,(106413/200000)⟩⟩,
   .regular ⟨.polynomial 53,[34, 662, 658, 14, 33, 664, 58],⟨areaIndex (2,3,7),true,(282999/1000000)⟩⟩, .regular ⟨.polynomial 72,[27, 659, 63, 43, 663, 662, 45],⟨areaIndex (2,4,8),true,(56871/250000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(56871/250000)⟩, ⟨areaIndex (2,3,7),true,(282999/1000000)⟩, ⟨areaIndex (2,5,9),true,(106413/200000)⟩,
   ⟨areaIndex (0,3,7),true,(199071/1000000)⟩, ⟨areaIndex (0,7,8),true,(186351/1000000)⟩, ⟨areaIndex (0,3,8),true,(215967/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(50941/200000)⟩, ⟨areaIndex (1,7,9),true,(149799/1000000)⟩, ⟨areaIndex (0,3,4),true,(114709/500000)⟩,
   ⟨areaIndex (0,3,7),true,(38969/200000)⟩, ⟨areaIndex (2,4,9),true,(171567/1000000)⟩, ⟨areaIndex (5,7,8),true,(76891/500000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 93,[22, 28, 2, 13, 669, 65, 606],⟨areaIndex (4,7,9),true,(3143/15625)⟩⟩, .regular ⟨.polynomial 82,[23, 1, 3, 663, 670, 19, 607],⟨areaIndex (4,8,9),true,(5551/40000)⟩⟩,
   .regular ⟨.polynomial 54,[46, 686, 42, 29, 72, 47, 653],⟨areaIndex (5,7,9),true,(268677/1000000)⟩⟩, .regular ⟨.polynomial 19,[20, 6, 679],⟨areaIndex (0,1,3),true,(465067/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[33, 8, 668],⟨areaIndex (0,2,8),true,(241189/500000)⟩⟩, .regular ⟨.polynomial 20,[10, 24, 665],⟨areaIndex (0,3,5),true,(551349/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[692, 25, 24],⟨areaIndex (0,4,5),true,(2771/6250)⟩⟩, .regular ⟨.polynomial 83,[23, 41, 8],⟨areaIndex (1,2,3),true,(60027/200000)⟩⟩,
   .regular ⟨.polynomial 94,[23, 684, 63],⟨areaIndex (1,2,3),false,(683139/1000000)⟩⟩, .regular ⟨.polynomial 22,[25, 683, 37],⟨areaIndex (1,2,4),true,(495857/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[48, 22, 68],⟨areaIndex (1,2,5),true,(178421/500000)⟩⟩, .regular ⟨.polynomial 95,[48, 654, 80],⟨areaIndex (1,4,5),false,(10717/12500)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (1,4,5),false,(10717/12500)⟩, ⟨areaIndex (1,2,5),true,(178421/500000)⟩, ⟨areaIndex (1,2,4),true,(495857/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(683139/1000000)⟩, ⟨areaIndex (1,2,3),true,(60027/200000)⟩, ⟨areaIndex (0,4,5),true,(2771/6250)⟩,
   ⟨areaIndex (0,3,5),true,(551349/1000000)⟩, ⟨areaIndex (0,2,8),true,(241189/500000)⟩, ⟨areaIndex (0,1,3),true,(465067/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(268677/1000000)⟩, ⟨areaIndex (4,8,9),true,(5551/40000)⟩, ⟨areaIndex (4,7,9),true,(3143/15625)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 85,[688, 686, 25],⟨areaIndex (1,3,4),true,(173751/500000)⟩⟩, .regular ⟨.polynomial 73,[48, 25, 673],⟨areaIndex (1,3,5),true,(438529/500000)⟩⟩,
   .regular ⟨.polynomial 96,[688, 21, 13],⟨areaIndex (1,4,9),true,(443951/1000000)⟩⟩, .regular ⟨.polynomial 79,[16, 681, 46],⟨areaIndex (2,3,5),true,(811661/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[682, 680, 27],⟨areaIndex (2,5,8),true,(169891/500000)⟩⟩, .regular ⟨.polynomial 74,[683, 44, 14],⟨areaIndex (2,5,9),true,(539419/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[678, 84, 29],⟨areaIndex (3,5,7),true,(442337/1000000)⟩⟩, .regular ⟨.polynomial 28,[12],⟨areaIndex (0,2,5),true,(2771/6250)⟩⟩,
   .regular ⟨.polynomial 29,[4],⟨areaIndex (3,4,5),false,(188339/1000000)⟩⟩, .regular ⟨.polynomial 30,[45],⟨areaIndex (2,4,5),false,(871773/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[65],⟨areaIndex (2,3,4),false,(11201/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[675, 30, 707, 40, 28, 58, 44],⟨areaIndex (3,7,8),true,(4063/20000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(4063/20000)⟩, ⟨areaIndex (2,3,4),false,(11201/40000)⟩, ⟨areaIndex (2,4,5),false,(871773/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(188339/1000000)⟩, ⟨areaIndex (0,2,5),true,(2771/6250)⟩, ⟨areaIndex (3,5,7),true,(442337/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(539419/1000000)⟩, ⟨areaIndex (2,5,8),true,(169891/500000)⟩, ⟨areaIndex (2,3,5),true,(811661/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(443951/1000000)⟩, ⟨areaIndex (1,3,5),true,(438529/500000)⟩, ⟨areaIndex (1,3,4),true,(173751/500000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[673, 51, 708, 53, 710, 24, 22],⟨areaIndex (4,7,8),true,(31379/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[672, 43, 44, 711, 21, 12, 11],⟨areaIndex (1,3,8),true,(85467/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[673, 44, 45, 712, 43, 700, 40],⟨areaIndex (1,7,8),true,(131863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[670, 8, 41, 703, 670],⟨areaIndex (1,5,7),false,(227417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[671, 9, 42, 704, 15, 691],⟨areaIndex (3,4,7),true,(163973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[672, 689, 41, 3, 672],⟨areaIndex (1,5,8),false,(117459/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[673, 690, 42, 4, 22, 14],⟨areaIndex (2,3,8),true,(94621/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[674, 691, 43, 5, 20, 637],⟨areaIndex (2,5,8),false,(49607/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[675, 692, 44, 6, 711, 701, 14],⟨areaIndex (2,8,9),true,(8927/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,4,5, true⟩,[676, 693, 45, 7, 21, 12],⟨areaIndex (4,5,8),false,(119769/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[640, 15, 700, 35, 11, 13],⟨areaIndex (3,4,7),false,(44541/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[641, 695, 18, 4, 733, 31, 731],⟨areaIndex (0,1,8),true,(3631/15625)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(3631/15625)⟩, ⟨areaIndex (3,4,7),false,(44541/200000)⟩, ⟨areaIndex (4,5,8),false,(119769/500000)⟩,
   ⟨areaIndex (2,8,9),true,(8927/31250)⟩, ⟨areaIndex (2,5,8),false,(49607/125000)⟩, ⟨areaIndex (2,3,8),true,(94621/250000)⟩,
   ⟨areaIndex (1,5,8),false,(117459/250000)⟩, ⟨areaIndex (3,4,7),true,(163973/1000000)⟩, ⟨areaIndex (1,5,7),false,(227417/500000)⟩,
   ⟨areaIndex (1,7,8),true,(131863/1000000)⟩, ⟨areaIndex (1,3,8),true,(85467/200000)⟩, ⟨areaIndex (4,7,8),true,(31379/250000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[642, 696, 19, 5, 28, 679],⟨areaIndex (1,3,8),false,(486929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[643, 697, 20, 6, 27, 24, 25],⟨areaIndex (1,4,8),false,(6681/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,7, true⟩,[644, 698, 21, 7, 54, 714, 10],⟨areaIndex (1,7,8),false,(183307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[645, 699, 22, 8, 645],⟨areaIndex (2,3,8),false,(237109/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[646, 700, 23, 9, 83, 703],⟨areaIndex (4,5,8),true,(108663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[9, 52, 705, 707, 21, 36],⟨areaIndex (0,2,7),true,(216939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,3, false⟩,[10, 53, 706, 708, 693, 36, 47],⟨areaIndex (0,3,7),false,(282131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[11, 54, 707, 709, 693, 36, 729],⟨areaIndex (0,4,7),false,(68541/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,5, false⟩,[12, 55, 708, 710, 12],⟨areaIndex (2,5,7),false,(75037/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[13, 56, 709, 711, 27, 12],⟨areaIndex (2,7,9),true,(193351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[14, 57, 710, 712, 6, 706],⟨areaIndex (3,7,8),false,(115083/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[15, 58, 711, 713, 716, 69, 68],⟨areaIndex (3,7,9),true,(152539/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(152539/1000000)⟩, ⟨areaIndex (3,7,8),false,(115083/500000)⟩, ⟨areaIndex (2,7,9),true,(193351/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(75037/500000)⟩, ⟨areaIndex (0,4,7),false,(68541/200000)⟩, ⟨areaIndex (0,3,7),false,(282131/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(216939/1000000)⟩, ⟨areaIndex (4,5,8),true,(108663/1000000)⟩, ⟨areaIndex (2,3,8),false,(237109/500000)⟩,
   ⟨areaIndex (1,7,8),false,(183307/1000000)⟩, ⟨areaIndex (1,4,8),false,(6681/25000)⟩, ⟨areaIndex (1,3,8),false,(486929/1000000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[16, 59, 712, 714, 26, 14],⟨areaIndex (4,5,7),false,(519321/1000000)⟩⟩, .regular ⟨.polynomial 33,[713, 24],⟨areaIndex (2,4,5),true,(362683/500000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 53, 51],⟨areaIndex (0,2,3),true,(699009/1000000)⟩⟩, .regular ⟨.polynomial 36,[9, 55, 715],⟨areaIndex (0,2,8),true,(49629/100000)⟩⟩,
   .regular ⟨.polynomial 60,[68, 25, 716],⟨areaIndex (1,2,8),true,(416607/1000000)⟩⟩, .regular ⟨.polynomial 39,[729, 727, 24],⟨areaIndex (1,3,4),true,(349973/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[28, 66, 714],⟨areaIndex (1,3,5),true,(443547/500000)⟩⟩, .regular ⟨.polynomial 68,[731, 28, 31],⟨areaIndex (1,3,8),true,(428013/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[76, 68, 15],⟨areaIndex (1,4,5),true,(15881/25000)⟩⟩, .regular ⟨.polynomial 69,[58, 723, 38],⟨areaIndex (2,3,5),true,(25573/31250)⟩⟩,
   .regular ⟨.polynomial 41,[724, 12, 55],⟨areaIndex (2,5,9),true,(138757/250000)⟩⟩, .regular ⟨.polynomial 61,[719, 35, 70],⟨areaIndex (3,5,7),true,(112483/250000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(112483/250000)⟩, ⟨areaIndex (2,5,9),true,(138757/250000)⟩, ⟨areaIndex (2,3,5),true,(25573/31250)⟩,
   ⟨areaIndex (1,4,5),true,(15881/25000)⟩, ⟨areaIndex (1,3,8),true,(428013/1000000)⟩, ⟨areaIndex (1,3,5),true,(443547/500000)⟩,
   ⟨areaIndex (1,3,4),true,(349973/1000000)⟩, ⟨areaIndex (1,2,8),true,(416607/1000000)⟩, ⟨areaIndex (0,2,8),true,(49629/100000)⟩,
   ⟨areaIndex (0,2,3),true,(699009/1000000)⟩, ⟨areaIndex (2,4,5),true,(362683/500000)⟩, ⟨areaIndex (4,5,7),false,(519321/1000000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 97,[19, 35, 71],⟨areaIndex (4,5,7),true,(387961/1000000)⟩⟩, .regular ⟨.polynomial 42,[41, 725, 9, 727, 29],⟨areaIndex (0,2,7),true,(220199/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[12, 726, 62, 728, 30],⟨areaIndex (2,4,7),true,(55823/250000)⟩⟩, .regular ⟨.polynomial 98,[59, 725, 68, 9, 26],⟨areaIndex (0,3,4),true,(244047/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[13, 725, 0, 733, 41],⟨areaIndex (0,3,9),true,(313201/1000000)⟩⟩, .regular ⟨.polynomial 70,[11, 7, 56, 44, 708],⟨areaIndex (2,3,4),true,(159299/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 727, 735, 729, 43],⟨areaIndex (3,5,9),true,(151333/500000)⟩⟩, .regular ⟨.polynomial 99,[17, 0, 8, 730, 673],⟨areaIndex (4,5,9),true,(74741/250000)⟩⟩,
   .regular ⟨.polynomial 71,[71, 742, 74, 744, 33],⟨areaIndex (0,1,7),true,(189493/1000000)⟩⟩, .regular ⟨.polynomial 100,[7, 21, 753, 70, 26],⟨areaIndex (2,7,9),true,(10617/50000)⟩⟩,
   .regular ⟨.polynomial 49,[746, 7, 744, 71, 35],⟨areaIndex (1,2,7),true,(211423/1000000)⟩⟩, .regular ⟨.polynomial 63,[747, 10, 745, 11, 36],⟨areaIndex (1,5,7),true,(174949/500000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(174949/500000)⟩, ⟨areaIndex (1,2,7),true,(211423/1000000)⟩, ⟨areaIndex (2,7,9),true,(10617/50000)⟩,
   ⟨areaIndex (0,1,7),true,(189493/1000000)⟩, ⟨areaIndex (4,5,9),true,(74741/250000)⟩, ⟨areaIndex (3,5,9),true,(151333/500000)⟩,
   ⟨areaIndex (2,3,4),true,(159299/1000000)⟩, ⟨areaIndex (0,3,9),true,(313201/1000000)⟩, ⟨areaIndex (0,3,4),true,(244047/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(55823/250000)⟩, ⟨areaIndex (0,2,7),true,(220199/1000000)⟩, ⟨areaIndex (4,5,7),true,(387961/1000000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.polynomial 63,[748, 11, 746, 12, 44],⟨areaIndex (3,4,7),true,(42831/250000)⟩⟩, .regular ⟨.polynomial 101,[37, 735, 759, 17, 35],⟨areaIndex (0,3,8),true,(229819/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[22, 734, 0, 57, 34],⟨areaIndex (0,5,8),true,(65499/250000)⟩⟩, .regular ⟨.polynomial 64,[22, 735, 19, 58, 35],⟨areaIndex (1,5,8),true,(388377/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[59, 52, 740, 736, 36],⟨areaIndex (5,7,8),true,(163797/1000000)⟩⟩, .regular ⟨.polynomial 104,[739, 0, 737, 52, 30],⟨areaIndex (4,5,8),true,(58449/500000)⟩⟩,
   .regular ⟨.polynomial 105,[719, 34, 21, 762, 10, 9, 63],⟨areaIndex (0,5,7),false,(485261/1000000)⟩⟩, .regular ⟨.polynomial 80,[13, 763, 740, 17, 748, 85, 36],⟨areaIndex (2,4,9),true,(104527/500000)⟩⟩,
   .regular ⟨.polynomial 91,[32, 776, 764, 25, 15, 8, 721],⟨areaIndex (0,3,7),true,(42693/200000)⟩⟩, .regular ⟨.polynomial 106,[743, 12, 767, 757, 7, 755, 42],⟨areaIndex (0,3,4),true,(259919/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[743, 11, 2, 758, 751, 756, 59],⟨areaIndex (1,7,9),true,(42633/250000)⟩⟩, .regular ⟨.polynomial 66,[1, 749, 10, 63, 2, 33, 689],⟨areaIndex (0,4,7),true,(140557/500000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(140557/500000)⟩, ⟨areaIndex (1,7,9),true,(42633/250000)⟩, ⟨areaIndex (0,3,4),true,(259919/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(42693/200000)⟩, ⟨areaIndex (2,4,9),true,(104527/500000)⟩, ⟨areaIndex (0,5,7),false,(485261/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(58449/500000)⟩, ⟨areaIndex (5,7,8),true,(163797/1000000)⟩, ⟨areaIndex (1,5,8),true,(388377/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(65499/250000)⟩, ⟨areaIndex (0,3,8),true,(229819/1000000)⟩, ⟨areaIndex (3,4,7),true,(42831/250000)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.polynomial 14,[2, 67, 746, 64, 770, 26, 62],⟨areaIndex (0,3,8),true,(117951/500000)⟩⟩, .regular ⟨.polynomial 53,[30, 749, 745, 14, 29, 751, 55],⟨areaIndex (2,3,7),true,(302163/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[17, 5, 762],⟨areaIndex (0,1,3),true,(247979/500000)⟩⟩, .regular ⟨.polynomial 20,[2, 12, 747],⟨areaIndex (0,3,5),true,(295449/500000)⟩⟩,
   .regular ⟨.polynomial 107,[4, 9, 39],⟨areaIndex (0,4,5),false,(180867/250000)⟩⟩, .regular ⟨.polynomial 108,[18, 17, 44],⟨areaIndex (1,2,5),true,(411247/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[766, 764, 17],⟨areaIndex (1,3,4),true,(89331/250000)⟩⟩, .regular ⟨.polynomial 73,[35, 15, 751],⟨areaIndex (1,3,5),true,(90939/100000)⟩⟩,
   .regular ⟨.polynomial 79,[6, 758, 32],⟨areaIndex (2,3,5),true,(169019/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[745, 10, 777, 24, 11, 2, 754],⟨areaIndex (3,4,7),true,(87829/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[743, 24, 778, 32, 6, 1, 27],⟨areaIndex (3,5,7),true,(469193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[6, 17, 20, 781, 8, 4, 3],⟨areaIndex (1,3,8),true,(450691/1000000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(450691/1000000)⟩, ⟨areaIndex (3,5,7),true,(469193/1000000)⟩, ⟨areaIndex (3,4,7),true,(87829/500000)⟩,
   ⟨areaIndex (2,3,5),true,(169019/200000)⟩, ⟨areaIndex (1,3,5),true,(90939/100000)⟩, ⟨areaIndex (1,3,4),true,(89331/250000)⟩,
   ⟨areaIndex (1,2,5),true,(411247/1000000)⟩, ⟨areaIndex (0,4,5),false,(180867/250000)⟩, ⟨areaIndex (0,3,5),true,(295449/500000)⟩,
   ⟨areaIndex (0,1,3),true,(247979/500000)⟩, ⟨areaIndex (2,3,7),true,(302163/1000000)⟩, ⟨areaIndex (0,3,8),true,(117951/500000)⟩] ++ state59

theorem steps60_checked : replay facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[7, 18, 21, 782, 15, 2, 1],⟨areaIndex (3,7,8),true,(439/2000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[740, 757, 21, 1, 7, 703],⟨areaIndex (2,5,8),false,(23147/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[704, 3, 764, 12, 704],⟨areaIndex (2,3,7),false,(344807/1000000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(344807/1000000)⟩, ⟨areaIndex (2,5,8),false,(23147/62500)⟩, ⟨areaIndex (3,7,8),true,(439/2000)⟩] ++ state60

theorem steps61_checked : replay facts clauses state60 steps61 = some state61 := by decide +kernel

def zeroTest : BaryTest := ⟨(2,8,5), 7,3,7, true⟩

def zeroInputs : List Endpoint := [⟨areaIndex (2,5,8),false,(23147/62500)⟩, ⟨areaIndex (5,7,8),true,(163797/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,3,7),false,(344807/1000000)⟩, ⟨areaIndex (3,5,7),true,(469193/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(439/2000)⟩]

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hb58 := replay_sound hs hx hr hb57 steps57_checked
  have hb59 := replay_sound hs hx hr hb58 steps58_checked
  have hb60 := replay_sound hs hx hr hb59 steps59_checked
  have hb61 := replay_sound hs hx hr hb60 steps60_checked
  have hb62 := replay_sound hs hx hr hb61 steps61_checked
  have hsub : zeroInputs.all (state61.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb62 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-60323617/46294000000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppppmStage0
