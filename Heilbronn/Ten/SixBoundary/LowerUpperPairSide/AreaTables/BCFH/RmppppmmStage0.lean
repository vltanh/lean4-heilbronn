module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmppppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppmmStage0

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
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(133984059633/200000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(94978837/100000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(136923386341/200000000000)⟩,
   ⟨areaIndex (1,2,8),false,(345193393269/500000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,8,9),false,(384973/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,8),false,(30341617029/40000000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(86943504017/100000000000)⟩,
   ⟨areaIndex (0,1,4),false,(1505911309/2000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(13056495983/100000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(53991/100000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,8) false false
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
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (345193393269/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (384973/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (30341617029/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (86943504017/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (13056495983/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (53991/100000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation5 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,8⟩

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

def relation12 : Relation := .six 1 7 2 3 5 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 5 0 3 4 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 7 1 3 5 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 5 0 2 4 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 4 7 0 1 3 5

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 4 8 0 1 3 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 8 2 3 4 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,3,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,4,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,4,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,2,4,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,5,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def terms25 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms26 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms27 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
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

def relation37 : Relation := .fan (1,2,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,2,8) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,3,4) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,4,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (4,5,7) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 1 4 2 5 7 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,2,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (2,5,7,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (4,5,7,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def terms50 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation51 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (1,2,7,8)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨8,1,2,3,5⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   clause25_holds S hs,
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
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   clause50_holds S hs,
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 42, 26],⟨areaIndex (1,5,8),false,(618171/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 33, 27],⟨areaIndex (2,3,8),false,(577789/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 34, 26],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 3,[68, 57, 66, 64, 21],⟨areaIndex (0,2,5),true,(50573/500000)⟩⟩,
   .regular ⟨.polynomial 4,[69, 40, 0, 53, 20],⟨areaIndex (1,2,5),true,(52611/500000)⟩⟩, .regular ⟨.polynomial 5,[41, 36, 40, 38, 5],⟨areaIndex (2,4,7),true,(109253/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[56, 32, 48, 44, 10],⟨areaIndex (2,3,8),true,(204283/1000000)⟩⟩, .regular ⟨.polynomial 7,[70, 43, 61, 2, 10],⟨areaIndex (0,2,5),true,(6657/62500)⟩⟩,
   .regular ⟨.polynomial 8,[3, 34, 52, 40, 10],⟨areaIndex (1,5,8),true,(42833/200000)⟩⟩, .regular ⟨.polynomial 9,[45, 35, 41, 39, 11],⟨areaIndex (4,5,8),true,(11909/125000)⟩⟩,
   .regular ⟨.polynomial 10,[69, 0, 63, 42, 7],⟨areaIndex (0,5,8),true,(103081/1000000)⟩⟩, .regular ⟨.polynomial 11,[37, 76, 43, 75, 4, 74, 13],⟨areaIndex (0,1,8),true,(22213/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(22213/200000)⟩, ⟨areaIndex (0,5,8),true,(103081/1000000)⟩, ⟨areaIndex (4,5,8),true,(11909/125000)⟩,
   ⟨areaIndex (1,5,8),true,(42833/200000)⟩, ⟨areaIndex (0,2,5),true,(6657/62500)⟩, ⟨areaIndex (2,3,8),true,(204283/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(109253/1000000)⟩, ⟨areaIndex (1,2,5),true,(52611/500000)⟩, ⟨areaIndex (0,2,5),true,(50573/500000)⟩,
   ⟨areaIndex (2,4,8),false,(509577/1000000)⟩, ⟨areaIndex (2,3,8),false,(577789/1000000)⟩, ⟨areaIndex (1,5,8),false,(618171/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[50, 52, 38, 60, 44, 55, 10],⟨areaIndex (1,5,7),true,(171581/1000000)⟩⟩, .regular ⟨.polynomial 13,[71, 45, 41, 5, 66, 51, 14],⟨areaIndex (0,3,8),true,(125769/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[58, 45, 40, 62, 56, 47, 13],⟨areaIndex (2,3,7),true,(160373/1000000)⟩⟩, .regular ⟨.polynomial 15,[76, 41, 68, 53, 74, 45, 28],⟨areaIndex (2,4,8),true,(79931/500000)⟩⟩,
   .regular ⟨.polynomial 16,[80, 41, 73, 57, 79, 45, 20],⟨areaIndex (0,4,7),true,(113553/1000000)⟩⟩, .regular ⟨.polynomial 17,[81, 7, 61, 70, 80, 45, 30],⟨areaIndex (1,4,8),true,(113359/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[57, 38, 48, 49, 56, 41, 19],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩, .regular ⟨.polynomial 19,[5, 8, 45],⟨areaIndex (0,3,5),true,(6437/20000)⟩⟩,
   .regular ⟨.polynomial 20,[73, 9, 10],⟨areaIndex (0,4,5),true,(291353/1000000)⟩⟩, .regular ⟨.polynomial 21,[4, 72, 43],⟨areaIndex (0,4,9),true,(299553/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[70, 63, 16],⟨areaIndex (1,2,4),true,(295253/1000000)⟩⟩, .regular ⟨.polynomial 23,[24, 7, 13],⟨areaIndex (2,5,8),false,(626443/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(626443/1000000)⟩, ⟨areaIndex (1,2,4),true,(295253/1000000)⟩, ⟨areaIndex (0,4,9),true,(299553/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(291353/1000000)⟩, ⟨areaIndex (0,3,5),true,(6437/20000)⟩, ⟨areaIndex (3,7,8),true,(19103/200000)⟩,
   ⟨areaIndex (1,4,8),true,(113359/1000000)⟩, ⟨areaIndex (0,4,7),true,(113553/1000000)⟩, ⟨areaIndex (2,4,8),true,(79931/500000)⟩,
   ⟨areaIndex (2,3,7),true,(160373/1000000)⟩, ⟨areaIndex (0,3,8),true,(125769/1000000)⟩, ⟨areaIndex (1,5,7),true,(171581/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[50, 5, 44],⟨areaIndex (3,5,7),true,(56303/200000)⟩⟩, .support 25 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [72, 1] ⟨areaIndex (1,2,5),true,(108151/1000000)⟩,
   .support 26 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [3, 31] ⟨areaIndex (1,2,3),true,(48831/500000)⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (0,2,5),true,(291353/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[58],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 29,[65],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[47, 15, 86, 90, 83, 14, 58],⟨areaIndex (4,7,8),true,(100151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[47, 25, 14, 91, 86, 68, 58],⟨areaIndex (3,7,9),true,(2321/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[46, 63, 84, 92, 90, 71, 60],⟨areaIndex (3,4,7),true,(50361/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[47, 64, 85, 93, 11, 67, 54],⟨areaIndex (4,7,9),true,(29581/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[46, 24, 23, 87, 98, 79, 78],⟨areaIndex (1,3,8),true,(328741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[47, 25, 24, 88, 97, 76, 22],⟨areaIndex (1,7,8),true,(51209/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(51209/500000)⟩, ⟨areaIndex (1,3,8),true,(328741/1000000)⟩, ⟨areaIndex (4,7,9),true,(29581/250000)⟩,
   ⟨areaIndex (3,4,7),true,(50361/500000)⟩, ⟨areaIndex (3,7,9),true,(2321/20000)⟩, ⟨areaIndex (4,7,8),true,(100151/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(291353/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(48831/500000)⟩, ⟨areaIndex (1,2,5),true,(108151/1000000)⟩, ⟨areaIndex (3,5,7),true,(56303/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[48, 26, 25, 89, 92, 3, 11],⟨areaIndex (3,7,8),true,(116621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[47, 56, 88, 89, 102, 84, 83],⟨areaIndex (1,2,7),true,(57733/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[46, 32, 79, 0, 26, 97, 91],⟨areaIndex (0,7,8),true,(58919/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[45, 70, 3, 1, 84, 78, 67],⟨areaIndex (3,4,7),true,(60913/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,0,2, true⟩,[44, 66, 31, 5, 105, 57, 55],⟨areaIndex (0,2,8),false,(747989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[45, 67, 32, 6, 45],⟨areaIndex (1,5,8),false,(56843/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[46, 68, 33, 7, 15, 80],⟨areaIndex (2,3,8),true,(239583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[47, 69, 34, 8, 17, 14],⟨areaIndex (2,5,8),false,(255263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[15, 19, 77, 29, 109, 108, 107],⟨areaIndex (0,1,7),true,(112071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[16, 71, 77, 2, 110, 109, 108],⟨areaIndex (0,1,8),true,(75107/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[17, 72, 78, 3, 18, 26],⟨areaIndex (0,5,8),true,(128877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[18, 73, 79, 4, 56, 54],⟨areaIndex (1,2,8),false,(671139/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(671139/1000000)⟩, ⟨areaIndex (0,5,8),true,(128877/1000000)⟩, ⟨areaIndex (0,1,8),true,(75107/500000)⟩,
   ⟨areaIndex (0,1,7),true,(112071/1000000)⟩, ⟨areaIndex (2,5,8),false,(255263/500000)⟩, ⟨areaIndex (2,3,8),true,(239583/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(56843/100000)⟩, ⟨areaIndex (0,2,8),false,(747989/1000000)⟩, ⟨areaIndex (3,4,7),true,(60913/500000)⟩,
   ⟨areaIndex (0,7,8),true,(58919/500000)⟩, ⟨areaIndex (1,2,7),true,(57733/500000)⟩, ⟨areaIndex (3,7,8),true,(116621/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[19, 74, 80, 5, 21, 52],⟨areaIndex (1,3,8),false,(114809/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[20, 75, 81, 6, 23, 93],⟨areaIndex (1,5,8),true,(28071/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[21, 76, 82, 7, 21],⟨areaIndex (2,3,8),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[22, 77, 83, 8, 87, 81],⟨areaIndex (4,5,8),true,(99767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[8, 72, 83, 85, 24, 111],⟨areaIndex (0,2,7),true,(51949/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 73, 84, 86, 89, 37],⟨areaIndex (2,4,7),true,(155543/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[18, 74],⟨areaIndex (1,3,5),true,(175567/250000)⟩⟩, .regular ⟨.polynomial 31,[86, 18],⟨areaIndex (2,3,5),true,(716471/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[87, 25],⟨areaIndex (2,4,5),true,(700001/1000000)⟩⟩, .regular ⟨.polynomial 33,[12, 113, 100],⟨areaIndex (0,1,3),true,(298071/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 19, 89],⟨areaIndex (0,2,8),true,(19671/62500)⟩⟩, .regular ⟨.polynomial 35,[45, 12, 85],⟨areaIndex (0,3,5),true,(173823/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(173823/500000)⟩, ⟨areaIndex (0,2,8),true,(19671/62500)⟩, ⟨areaIndex (0,1,3),true,(298071/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(700001/1000000)⟩, ⟨areaIndex (2,3,5),true,(716471/1000000)⟩, ⟨areaIndex (1,3,5),true,(175567/250000)⟩,
   ⟨areaIndex (2,4,7),true,(155543/1000000)⟩, ⟨areaIndex (0,2,7),true,(51949/500000)⟩, ⟨areaIndex (4,5,8),true,(99767/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (1,5,8),true,(28071/125000)⟩, ⟨areaIndex (1,3,8),false,(114809/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[116, 111, 28],⟨areaIndex (0,3,9),true,(6041/20000)⟩⟩, .regular ⟨.polynomial 37,[23, 102, 7],⟨areaIndex (1,2,4),true,(364009/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[24, 26, 93],⟨areaIndex (1,2,8),true,(77721/250000)⟩⟩, .regular ⟨.polynomial 39,[106, 104, 23],⟨areaIndex (1,3,4),true,(153913/500000)⟩⟩,
   .regular ⟨.polynomial 40,[46, 14, 12],⟨areaIndex (1,4,5),true,(218847/500000)⟩⟩, .regular ⟨.polynomial 41,[13, 34, 85],⟨areaIndex (4,5,7),true,(146459/500000)⟩⟩,
   .regular ⟨.polynomial 4,[131, 9, 38, 4, 82],⟨areaIndex (1,2,5),true,(97073/500000)⟩⟩, .regular ⟨.polynomial 42,[39, 98, 8, 100, 23],⟨areaIndex (0,2,7),true,(13801/125000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 99, 52, 101, 24],⟨areaIndex (2,4,7),true,(39159/250000)⟩⟩, .regular ⟨.polynomial 43,[11, 99, 9, 5, 73],⟨areaIndex (0,3,4),true,(17009/125000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 97, 107, 100, 40],⟨areaIndex (3,5,9),true,(49203/200000)⟩⟩, .regular ⟨.polynomial 45,[43, 97, 11, 103, 42],⟨areaIndex (0,5,8),true,(34203/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(34203/250000)⟩, ⟨areaIndex (3,5,9),true,(49203/200000)⟩, ⟨areaIndex (0,3,4),true,(17009/125000)⟩,
   ⟨areaIndex (2,4,7),true,(39159/250000)⟩, ⟨areaIndex (0,2,7),true,(13801/125000)⟩, ⟨areaIndex (1,2,5),true,(97073/500000)⟩,
   ⟨areaIndex (4,5,7),true,(146459/500000)⟩, ⟨areaIndex (1,4,5),true,(218847/500000)⟩, ⟨areaIndex (1,3,4),true,(153913/500000)⟩,
   ⟨areaIndex (1,2,8),true,(77721/250000)⟩, ⟨areaIndex (1,2,4),true,(364009/1000000)⟩, ⟨areaIndex (0,3,9),true,(6041/20000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 8,[5, 98, 17, 104, 43],⟨areaIndex (1,5,8),true,(235929/1000000)⟩⟩, .regular ⟨.polynomial 9,[16, 99, 105, 103, 44],⟨areaIndex (4,5,8),true,(50191/500000)⟩⟩,
   .regular ⟨.polynomial 46,[107, 56, 105, 9, 106, 115, 82],⟨areaIndex (5,7,8),true,(99493/1000000)⟩⟩, .regular ⟨.polynomial 12,[19, 39, 101, 37, 107, 118, 24],⟨areaIndex (1,5,7),true,(6429/31250)⟩⟩,
   .regular ⟨.polynomial 13,[6, 108, 104, 48, 129, 20, 77],⟨areaIndex (0,3,8),true,(149381/1000000)⟩⟩, .regular ⟨.polynomial 14,[22, 108, 103, 39, 42, 110, 35],⟨areaIndex (2,3,7),true,(187573/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[139, 104, 131, 22, 19, 108, 91],⟨areaIndex (2,4,8),true,(41503/250000)⟩⟩, .regular ⟨.polynomial 16,[21, 13, 19, 120, 142, 39, 83],⟨areaIndex (0,4,7),true,(132271/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[22, 6, 25, 133, 143, 108, 93],⟨areaIndex (1,4,8),true,(29507/250000)⟩⟩, .regular ⟨.polynomial 47,[13, 42, 112],⟨areaIndex (0,2,8),true,(160623/500000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 10, 108],⟨areaIndex (0,3,5),true,(379193/1000000)⟩⟩, .regular ⟨.polynomial 20,[136, 11, 9],⟨areaIndex (0,4,5),true,(165097/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(165097/500000)⟩, ⟨areaIndex (0,3,5),true,(379193/1000000)⟩, ⟨areaIndex (0,2,8),true,(160623/500000)⟩,
   ⟨areaIndex (1,4,8),true,(29507/250000)⟩, ⟨areaIndex (0,4,7),true,(132271/1000000)⟩, ⟨areaIndex (2,4,8),true,(41503/250000)⟩,
   ⟨areaIndex (2,3,7),true,(187573/1000000)⟩, ⟨areaIndex (0,3,8),true,(149381/1000000)⟩, ⟨areaIndex (1,5,7),true,(6429/31250)⟩,
   ⟨areaIndex (5,7,8),true,(99493/1000000)⟩, ⟨areaIndex (4,5,8),true,(50191/500000)⟩, ⟨areaIndex (1,5,8),true,(235929/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 21,[4, 135, 50],⟨areaIndex (0,4,9),true,(68719/200000)⟩⟩, .regular ⟨.polynomial 22,[47, 126, 16],⟨areaIndex (1,2,4),true,(182551/500000)⟩⟩,
   .regular ⟨.polynomial 48,[119, 117, 11],⟨areaIndex (2,5,8),true,(285493/1000000)⟩⟩, .regular ⟨.polynomial 24,[113, 50, 12],⟨areaIndex (3,5,7),true,(154557/500000)⟩⟩,
   .regular ⟨.polynomial 49,[14, 57, 13],⟨areaIndex (4,5,7),true,(150013/500000)⟩⟩, .support 50 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [26, 40] ⟨areaIndex (1,2,3),true,(68217/500000)⟩,
   .regular ⟨.polynomial 27,[6],⟨areaIndex (0,2,5),true,(165097/500000)⟩⟩, .regular ⟨.polynomial 28,[35],⟨areaIndex (3,4,5),false,(283529/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[35],⟨areaIndex (2,3,4),false,(299999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[110, 15, 149, 25, 146, 14, 121],⟨areaIndex (4,7,8),true,(100809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[53, 125, 55, 26, 9, 128, 115],⟨areaIndex (4,7,9),true,(124157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[107, 21, 23, 148, 37, 31, 40],⟨areaIndex (1,3,8),true,(348237/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(348237/1000000)⟩, ⟨areaIndex (4,7,9),true,(124157/1000000)⟩, ⟨areaIndex (4,7,8),true,(100809/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(299999/1000000)⟩, ⟨areaIndex (3,4,5),false,(283529/1000000)⟩, ⟨areaIndex (0,2,5),true,(165097/500000)⟩,
   ⟨areaIndex (1,2,3),true,(68217/500000)⟩, ⟨areaIndex (4,5,7),true,(150013/500000)⟩, ⟨areaIndex (3,5,7),true,(154557/500000)⟩,
   ⟨areaIndex (2,5,8),true,(285493/1000000)⟩, ⟨areaIndex (1,2,4),true,(182551/500000)⟩, ⟨areaIndex (0,4,9),true,(68719/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[108, 22, 24, 149, 51, 137, 20],⟨areaIndex (1,7,8),true,(54489/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[109, 23, 25, 150, 153, 57, 9],⟨areaIndex (3,7,8),true,(61993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[110, 24, 26, 151, 37, 125, 27],⟨areaIndex (3,8,9),true,(27677/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[110, 4, 150, 19, 164, 13, 145],⟨areaIndex (1,2,7),true,(121751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[108, 31, 141, 0, 54, 18, 153],⟨areaIndex (0,7,8),true,(32977/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[53, 132, 4, 1, 37, 140, 129],⟨areaIndex (3,4,7),true,(7931/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[106, 128, 29, 6, 106],⟨areaIndex (1,5,8),false,(274467/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[107, 129, 30, 7, 13, 47],⟨areaIndex (2,3,8),true,(33099/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[108, 130, 31, 8, 37, 75],⟨areaIndex (2,5,8),false,(484591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[76, 17, 138, 27, 170, 47, 168],⟨areaIndex (0,1,7),true,(114027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[77, 132, 19, 2, 171, 48, 169],⟨areaIndex (0,1,8),true,(157549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[78, 133, 20, 3, 16, 24],⟨areaIndex (0,5,8),true,(153213/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(153213/1000000)⟩, ⟨areaIndex (0,1,8),true,(157549/1000000)⟩, ⟨areaIndex (0,1,7),true,(114027/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(484591/1000000)⟩, ⟨areaIndex (2,3,8),true,(33099/125000)⟩, ⟨areaIndex (1,5,8),false,(274467/500000)⟩,
   ⟨areaIndex (3,4,7),true,(7931/62500)⟩, ⟨areaIndex (0,7,8),true,(32977/250000)⟩, ⟨areaIndex (1,2,7),true,(121751/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(27677/200000)⟩, ⟨areaIndex (3,7,8),true,(61993/500000)⟩, ⟨areaIndex (1,7,8),true,(54489/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[79, 134, 21, 4, 117, 115],⟨areaIndex (1,2,8),false,(670553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[80, 135, 22, 5, 19, 113],⟨areaIndex (1,3,8),false,(562981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[81, 136, 23, 6, 43, 55],⟨areaIndex (1,5,8),true,(240957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[82, 137, 24, 7, 82],⟨areaIndex (2,3,8),false,(528507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[83, 138, 25, 8, 55, 142],⟨areaIndex (4,5,8),true,(12631/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[114, 24, 146, 44, 20, 21],⟨areaIndex (3,4,7),false,(10617/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[9, 39, 145, 147, 23, 32],⟨areaIndex (0,2,7),true,(6251/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 40, 146, 148, 58, 36],⟨areaIndex (2,4,7),true,(831/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 41, 147, 149, 153, 45, 17],⟨areaIndex (3,7,9),true,(5243/40000)⟩⟩, .regular ⟨.polynomial 30,[20, 42],⟨areaIndex (1,3,5),true,(715321/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[149, 20],⟨areaIndex (2,3,5),true,(180959/250000)⟩⟩, .regular ⟨.polynomial 32,[150, 25],⟨areaIndex (2,4,5),true,(700659/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(700659/1000000)⟩, ⟨areaIndex (2,3,5),true,(180959/250000)⟩, ⟨areaIndex (1,3,5),true,(715321/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(5243/40000)⟩, ⟨areaIndex (2,4,7),true,(831/5000)⟩, ⟨areaIndex (0,2,7),true,(6251/50000)⟩,
   ⟨areaIndex (3,4,7),false,(10617/40000)⟩, ⟨areaIndex (4,5,8),true,(12631/125000)⟩, ⟨areaIndex (2,3,8),false,(528507/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(240957/1000000)⟩, ⟨areaIndex (1,3,8),false,(562981/1000000)⟩, ⟨areaIndex (1,2,8),false,(670553/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 33,[14, 176, 163],⟨areaIndex (0,1,3),true,(300027/1000000)⟩⟩, .regular ⟨.polynomial 34,[6, 20, 152],⟨areaIndex (0,2,8),true,(43741/125000)⟩⟩,
   .regular ⟨.polynomial 35,[45, 14, 148],⟨areaIndex (0,3,5),true,(197797/500000)⟩⟩, .regular ⟨.polynomial 36,[179, 174, 6],⟨areaIndex (0,3,9),true,(12683/40000)⟩⟩,
   .regular ⟨.polynomial 37,[24, 165, 8],⟨areaIndex (1,2,4),true,(380951/1000000)⟩⟩, .regular ⟨.polynomial 39,[168, 166, 23],⟨areaIndex (1,3,4),true,(4889/15625)⟩⟩,
   .regular ⟨.polynomial 40,[45, 15, 13],⟨areaIndex (1,4,5),true,(460033/1000000)⟩⟩, .regular ⟨.polynomial 41,[14, 33, 52],⟨areaIndex (4,5,7),true,(6027/20000)⟩⟩,
   .regular ⟨.polynomial 4,[193, 8, 37, 3, 144],⟨areaIndex (1,2,5),true,(216599/1000000)⟩⟩, .regular ⟨.polynomial 42,[38, 160, 7, 162, 24],⟨areaIndex (0,2,7),true,(5221/40000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 161, 26, 163, 25],⟨areaIndex (2,3,7),true,(189731/1000000)⟩⟩, .regular ⟨.polynomial 5,[11, 162, 52, 164, 26],⟨areaIndex (2,4,7),true,(83163/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(83163/500000)⟩, ⟨areaIndex (2,3,7),true,(189731/1000000)⟩, ⟨areaIndex (0,2,7),true,(5221/40000)⟩,
   ⟨areaIndex (1,2,5),true,(216599/1000000)⟩, ⟨areaIndex (4,5,7),true,(6027/20000)⟩, ⟨areaIndex (1,4,5),true,(460033/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(4889/15625)⟩, ⟨areaIndex (1,2,4),true,(380951/1000000)⟩, ⟨areaIndex (0,3,9),true,(12683/40000)⟩,
   ⟨areaIndex (0,3,5),true,(197797/500000)⟩, ⟨areaIndex (0,2,8),true,(43741/125000)⟩, ⟨areaIndex (0,1,3),true,(300027/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 43,[11, 162, 9, 6, 136],⟨areaIndex (0,3,4),true,(38297/250000)⟩⟩, .regular ⟨.polynomial 45,[42, 159, 10, 46, 104],⟨areaIndex (0,5,8),true,(19797/125000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 160, 16, 47, 105],⟨areaIndex (1,5,8),true,(30921/125000)⟩⟩, .regular ⟨.polynomial 9,[15, 161, 48, 165, 106],⟨areaIndex (4,5,8),true,(20223/200000)⟩⟩,
   .regular ⟨.polynomial 52,[179, 4, 177, 5, 22],⟨areaIndex (1,2,7),true,(24951/200000)⟩⟩, .regular ⟨.polynomial 46,[170, 56, 168, 10, 50, 178, 145],⟨areaIndex (5,7,8),true,(25877/250000)⟩⟩,
   .regular ⟨.polynomial 12,[19, 41, 164, 1, 51, 181, 26],⟨areaIndex (1,5,7),true,(44289/200000)⟩⟩, .regular ⟨.polynomial 13,[6, 52, 167, 48, 192, 20, 140],⟨areaIndex (0,3,8),true,(160801/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[22, 171, 166, 3, 44, 173, 37],⟨areaIndex (2,3,7),true,(201323/1000000)⟩⟩, .regular ⟨.polynomial 15,[202, 167, 194, 22, 19, 171, 154],⟨areaIndex (2,4,8),true,(170509/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[21, 14, 19, 183, 205, 40, 146],⟨areaIndex (0,4,7),true,(4387/31250)⟩⟩, .regular ⟨.polynomial 17,[22, 7, 25, 196, 206, 171, 156],⟨areaIndex (1,4,8),true,(2997/25000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(2997/25000)⟩, ⟨areaIndex (0,4,7),true,(4387/31250)⟩, ⟨areaIndex (2,4,8),true,(170509/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(201323/1000000)⟩, ⟨areaIndex (0,3,8),true,(160801/1000000)⟩, ⟨areaIndex (1,5,7),true,(44289/200000)⟩,
   ⟨areaIndex (5,7,8),true,(25877/250000)⟩, ⟨areaIndex (1,2,7),true,(24951/200000)⟩, ⟨areaIndex (4,5,8),true,(20223/200000)⟩,
   ⟨areaIndex (1,5,8),true,(30921/125000)⟩, ⟨areaIndex (0,5,8),true,(19797/125000)⟩, ⟨areaIndex (0,3,4),true,(38297/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 47,[14, 43, 175],⟨areaIndex (0,2,8),true,(355433/1000000)⟩⟩, .regular ⟨.polynomial 19,[5, 11, 171],⟨areaIndex (0,3,5),true,(412177/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[199, 12, 10],⟨areaIndex (0,4,5),true,(352491/1000000)⟩⟩, .regular ⟨.polynomial 53,[10, 50, 178],⟨areaIndex (1,2,8),true,(326733/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[181, 179, 10],⟨areaIndex (2,5,8),true,(72377/250000)⟩⟩, .regular ⟨.polynomial 24,[175, 51, 11],⟨areaIndex (3,5,7),true,(160247/500000)⟩⟩,
   .regular ⟨.polynomial 49,[14, 56, 12],⟨areaIndex (4,5,7),true,(38179/125000)⟩⟩, .support 50 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [3, 41] ⟨areaIndex (1,2,3),true,(36731/250000)⟩,
   .regular ⟨.polynomial 27,[5],⟨areaIndex (0,2,5),true,(352491/1000000)⟩⟩, .regular ⟨.polynomial 28,[34],⟨areaIndex (3,4,5),false,(69041/250000)⟩⟩,
   .regular ⟨.polynomial 29,[34],⟨areaIndex (2,3,4),false,(299341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[172, 14, 211, 25, 208, 13, 183],⟨areaIndex (4,7,8),true,(10129/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(10129/100000)⟩, ⟨areaIndex (2,3,4),false,(299341/1000000)⟩, ⟨areaIndex (3,4,5),false,(69041/250000)⟩,
   ⟨areaIndex (0,2,5),true,(352491/1000000)⟩, ⟨areaIndex (1,2,3),true,(36731/250000)⟩, ⟨areaIndex (4,5,7),true,(38179/125000)⟩,
   ⟨areaIndex (3,5,7),true,(160247/500000)⟩, ⟨areaIndex (2,5,8),true,(72377/250000)⟩, ⟨areaIndex (1,2,8),true,(326733/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(352491/1000000)⟩, ⟨areaIndex (0,3,5),true,(412177/1000000)⟩, ⟨areaIndex (0,2,8),true,(355433/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[172, 24, 13, 26, 32, 193, 183],⟨areaIndex (3,7,9),true,(5411/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[169, 21, 23, 210, 36, 31, 39],⟨areaIndex (1,3,8),true,(35243/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[170, 22, 24, 211, 52, 199, 19],⟨areaIndex (1,7,8),true,(22227/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[171, 23, 25, 212, 215, 57, 9],⟨areaIndex (3,7,8),true,(63593/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[168, 28, 201, 23, 53, 15, 213],⟨areaIndex (0,7,8),true,(138293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[52, 192, 2, 24, 35, 200, 189],⟨areaIndex (3,4,7),true,(127711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[166, 188, 27, 4, 166],⟨areaIndex (1,5,8),false,(544741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[167, 189, 28, 5, 11, 44],⟨areaIndex (2,3,8),true,(271433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[168, 190, 29, 6, 35, 135],⟨areaIndex (2,5,8),false,(478641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[136, 15, 198, 24, 230, 44, 228],⟨areaIndex (0,1,7),true,(114227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[137, 192, 17, 2, 231, 45, 229],⟨areaIndex (0,1,8),true,(159081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[138, 193, 18, 3, 14, 21],⟨areaIndex (0,5,8),true,(83853/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(83853/500000)⟩, ⟨areaIndex (0,1,8),true,(159081/1000000)⟩, ⟨areaIndex (0,1,7),true,(114227/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(478641/1000000)⟩, ⟨areaIndex (2,3,8),true,(271433/1000000)⟩, ⟨areaIndex (1,5,8),false,(544741/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(127711/1000000)⟩, ⟨areaIndex (0,7,8),true,(138293/1000000)⟩, ⟨areaIndex (3,7,8),true,(63593/500000)⟩,
   ⟨areaIndex (1,7,8),true,(22227/200000)⟩, ⟨areaIndex (1,3,8),true,(35243/100000)⟩, ⟨areaIndex (3,7,9),true,(5411/40000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[139, 194, 19, 4, 177, 175],⟨areaIndex (1,2,8),false,(670191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[140, 195, 20, 5, 17, 173],⟨areaIndex (1,3,8),false,(557523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[141, 196, 21, 6, 41, 52],⟨areaIndex (1,5,8),true,(125267/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[142, 197, 22, 7, 142],⟨areaIndex (2,3,8),false,(131123/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[143, 198, 23, 8, 52, 202],⟨areaIndex (4,5,8),true,(101527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[174, 22, 206, 41, 18, 19],⟨areaIndex (3,4,7),false,(26339/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[9, 36, 205, 207, 21, 29],⟨areaIndex (0,2,7),true,(137549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 37, 206, 208, 55, 33],⟨areaIndex (2,4,7),true,(42317/250000)⟩⟩,
   .regular ⟨.polynomial 30,[17, 38],⟨areaIndex (1,3,5),true,(721493/1000000)⟩⟩, .regular ⟨.polynomial 31,[208, 17],⟨areaIndex (2,3,5),true,(181759/250000)⟩⟩,
   .regular ⟨.polynomial 32,[209, 22],⟨areaIndex (2,4,5),true,(35057/50000)⟩⟩, .regular ⟨.polynomial 33,[13, 235, 222],⟨areaIndex (0,1,3),true,(300227/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(300227/1000000)⟩, ⟨areaIndex (2,4,5),true,(35057/50000)⟩, ⟨areaIndex (2,3,5),true,(181759/250000)⟩,
   ⟨areaIndex (1,3,5),true,(721493/1000000)⟩, ⟨areaIndex (2,4,7),true,(42317/250000)⟩, ⟨areaIndex (0,2,7),true,(137549/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(26339/100000)⟩, ⟨areaIndex (4,5,8),true,(101527/1000000)⟩, ⟨areaIndex (2,3,8),false,(131123/250000)⟩,
   ⟨areaIndex (1,5,8),true,(125267/500000)⟩, ⟨areaIndex (1,3,8),false,(557523/1000000)⟩, ⟨areaIndex (1,2,8),false,(670191/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 34,[5, 19, 211],⟨areaIndex (0,2,8),true,(184421/500000)⟩⟩, .regular ⟨.polynomial 35,[41, 13, 207],⟨areaIndex (0,3,5),true,(421507/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[238, 233, 25],⟨areaIndex (0,3,9),true,(12851/40000)⟩⟩, .regular ⟨.polynomial 37,[46, 224, 7],⟨areaIndex (1,2,4),true,(387023/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[227, 225, 22],⟨areaIndex (1,3,4),true,(313711/1000000)⟩⟩, .regular ⟨.polynomial 40,[41, 14, 12],⟨areaIndex (1,4,5),true,(471941/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 30, 48],⟨areaIndex (4,5,7),true,(12253/40000)⟩⟩, .regular ⟨.polynomial 4,[252, 8, 34, 3, 203],⟨areaIndex (1,2,5),true,(228713/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[35, 219, 7, 221, 23],⟨areaIndex (0,2,7),true,(28031/200000)⟩⟩, .regular ⟨.polynomial 5,[10, 220, 47, 222, 24],⟨areaIndex (2,4,7),true,(169361/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 220, 8, 5, 194],⟨areaIndex (0,3,4),true,(80871/500000)⟩⟩, .regular ⟨.polynomial 45,[38, 217, 9, 42, 162],⟨areaIndex (0,5,8),true,(34137/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(34137/200000)⟩, ⟨areaIndex (0,3,4),true,(80871/500000)⟩, ⟨areaIndex (2,4,7),true,(169361/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(28031/200000)⟩, ⟨areaIndex (1,2,5),true,(228713/1000000)⟩, ⟨areaIndex (4,5,7),true,(12253/40000)⟩,
   ⟨areaIndex (1,4,5),true,(471941/1000000)⟩, ⟨areaIndex (1,3,4),true,(313711/1000000)⟩, ⟨areaIndex (1,2,4),true,(387023/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(12851/40000)⟩, ⟨areaIndex (0,3,5),true,(421507/1000000)⟩, ⟨areaIndex (0,2,8),true,(184421/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 8,[4, 218, 15, 43, 163],⟨areaIndex (1,5,8),true,(126873/500000)⟩⟩, .regular ⟨.polynomial 9,[14, 219, 44, 223, 164],⟨areaIndex (4,5,8),true,(12697/125000)⟩⟩,
   .regular ⟨.polynomial 52,[237, 4, 235, 53, 20],⟨areaIndex (1,2,7),true,(32721/250000)⟩⟩, .regular ⟨.polynomial 46,[228, 51, 226, 9, 46, 236, 203],⟨areaIndex (5,7,8),true,(105639/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[18, 37, 222, 1, 47, 239, 24],⟨areaIndex (1,5,7),true,(228593/1000000)⟩⟩, .regular ⟨.polynomial 13,[6, 48, 225, 44, 250, 19, 198],⟨areaIndex (0,3,8),true,(83499/500000)⟩⟩,
   .regular ⟨.polynomial 14,[21, 229, 224, 3, 40, 231, 35],⟨areaIndex (2,3,7),true,(25711/125000)⟩⟩, .regular ⟨.polynomial 15,[260, 225, 252, 21, 18, 229, 212],⟨areaIndex (2,4,8),true,(86423/500000)⟩⟩,
   .regular ⟨.polynomial 16,[20, 13, 18, 241, 263, 38, 204],⟨areaIndex (0,4,7),true,(9029/62500)⟩⟩, .regular ⟨.polynomial 17,[21, 7, 24, 254, 264, 229, 214],⟨areaIndex (1,4,8),true,(15089/125000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 41, 233],⟨areaIndex (0,2,8),true,(46431/125000)⟩⟩, .regular ⟨.polynomial 19,[5, 11, 229],⟨areaIndex (0,3,5),true,(430683/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(430683/1000000)⟩, ⟨areaIndex (0,2,8),true,(46431/125000)⟩, ⟨areaIndex (1,4,8),true,(15089/125000)⟩,
   ⟨areaIndex (0,4,7),true,(9029/62500)⟩, ⟨areaIndex (2,4,8),true,(86423/500000)⟩, ⟨areaIndex (2,3,7),true,(25711/125000)⟩,
   ⟨areaIndex (0,3,8),true,(83499/500000)⟩, ⟨areaIndex (1,5,7),true,(228593/1000000)⟩, ⟨areaIndex (5,7,8),true,(105639/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(32721/250000)⟩, ⟨areaIndex (4,5,8),true,(12697/125000)⟩, ⟨areaIndex (1,5,8),true,(126873/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 20,[257, 12, 10],⟨areaIndex (0,4,5),true,(365261/1000000)⟩⟩, .regular ⟨.polynomial 53,[10, 46, 236],⟨areaIndex (1,2,8),true,(335019/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[239, 237, 10],⟨areaIndex (2,5,8),true,(291639/1000000)⟩⟩, .regular ⟨.polynomial 24,[233, 47, 11],⟨areaIndex (3,5,7),true,(13033/40000)⟩⟩,
   .support 50 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [2, 38] ⟨areaIndex (1,2,3),true,(152437/1000000)⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (0,2,5),true,(365261/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[32],⟨areaIndex (3,4,5),false,(68241/250000)⟩⟩, .regular ⟨.polynomial 29,[32],⟨areaIndex (2,3,4),false,(14943/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[229, 13, 268, 23, 265, 12, 240],⟨areaIndex (4,7,8),true,(5077/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[229, 23, 12, 24, 30, 250, 240],⟨areaIndex (3,7,9),true,(68427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[226, 20, 22, 267, 34, 29, 37],⟨areaIndex (1,3,8),true,(70737/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[227, 21, 23, 268, 49, 256, 18],⟨areaIndex (1,7,8),true,(11203/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(11203/100000)⟩, ⟨areaIndex (1,3,8),true,(70737/200000)⟩, ⟨areaIndex (3,7,9),true,(68427/500000)⟩,
   ⟨areaIndex (4,7,8),true,(5077/50000)⟩, ⟨areaIndex (2,3,4),false,(14943/50000)⟩, ⟨areaIndex (3,4,5),false,(68241/250000)⟩,
   ⟨areaIndex (0,2,5),true,(365261/1000000)⟩, ⟨areaIndex (1,2,3),true,(152437/1000000)⟩, ⟨areaIndex (3,5,7),true,(13033/40000)⟩,
   ⟨areaIndex (2,5,8),true,(291639/1000000)⟩, ⟨areaIndex (1,2,8),true,(335019/1000000)⟩, ⟨areaIndex (0,4,5),true,(365261/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[228, 22, 24, 269, 272, 54, 8],⟨areaIndex (3,7,8),true,(64271/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[225, 27, 258, 22, 50, 14, 270],⟨areaIndex (0,7,8),true,(88/625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[49, 249, 2, 23, 33, 257, 246],⟨areaIndex (3,4,7),true,(127877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[223, 245, 26, 4, 223],⟨areaIndex (1,5,8),false,(271743/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[224, 246, 27, 5, 11, 42],⟨areaIndex (2,3,8),true,(274011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[225, 247, 28, 6, 33, 192],⟨areaIndex (2,5,8),false,(238177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[193, 14, 255, 23, 287, 42, 285],⟨areaIndex (0,1,7),true,(14281/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[194, 15, 256, 24, 11, 12],⟨areaIndex (3,4,7),false,(32793/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[195, 250, 17, 3, 289, 44, 287],⟨areaIndex (0,1,8),true,(9977/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[196, 251, 18, 4, 15, 21],⟨areaIndex (0,5,8),true,(35187/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[197, 252, 19, 5, 235, 233],⟨areaIndex (1,2,8),false,(334999/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[198, 253, 20, 6, 18, 231],⟨areaIndex (1,3,8),false,(554631/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(554631/1000000)⟩, ⟨areaIndex (1,2,8),false,(334999/500000)⟩, ⟨areaIndex (0,5,8),true,(35187/200000)⟩,
   ⟨areaIndex (0,1,8),true,(9977/62500)⟩, ⟨areaIndex (3,4,7),false,(32793/125000)⟩, ⟨areaIndex (0,1,7),true,(14281/125000)⟩,
   ⟨areaIndex (2,5,8),false,(238177/500000)⟩, ⟨areaIndex (2,3,8),true,(274011/1000000)⟩, ⟨areaIndex (1,5,8),false,(271743/500000)⟩,
   ⟨areaIndex (3,4,7),true,(127877/1000000)⟩, ⟨areaIndex (0,7,8),true,(88/625)⟩, ⟨areaIndex (3,7,8),true,(64271/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[199, 254, 21, 7, 40, 51],⟨areaIndex (1,5,8),true,(255441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[200, 255, 22, 8, 200],⟨areaIndex (2,3,8),false,(522361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[201, 256, 23, 9, 51, 260],⟨areaIndex (4,5,8),true,(20359/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[9, 35, 262, 264, 21, 28],⟨areaIndex (0,2,7),true,(143829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 36, 263, 265, 53, 32],⟨areaIndex (2,4,7),true,(17063/100000)⟩⟩, .regular ⟨.polynomial 30,[17, 37],⟨areaIndex (1,3,5),true,(724519/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[265, 17],⟨areaIndex (2,3,5),true,(91049/125000)⟩⟩, .regular ⟨.polynomial 32,[266, 22],⟨areaIndex (2,4,5),true,(70139/100000)⟩⟩,
   .regular ⟨.polynomial 33,[13, 292, 279],⟨areaIndex (0,1,3),true,(37531/125000)⟩⟩, .regular ⟨.polynomial 34,[5, 19, 268],⟨areaIndex (0,2,8),true,(377629/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[40, 12, 264],⟨areaIndex (0,3,5),true,(435933/1000000)⟩⟩, .regular ⟨.polynomial 36,[295, 290, 25],⟨areaIndex (0,3,9),true,(161427/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(161427/500000)⟩, ⟨areaIndex (0,3,5),true,(435933/1000000)⟩, ⟨areaIndex (0,2,8),true,(377629/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(37531/125000)⟩, ⟨areaIndex (2,4,5),true,(70139/100000)⟩, ⟨areaIndex (2,3,5),true,(91049/125000)⟩,
   ⟨areaIndex (1,3,5),true,(724519/1000000)⟩, ⟨areaIndex (2,4,7),true,(17063/100000)⟩, ⟨areaIndex (0,2,7),true,(143829/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(20359/200000)⟩, ⟨areaIndex (2,3,8),false,(522361/1000000)⟩, ⟨areaIndex (1,5,8),true,(255441/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 37,[45, 281, 7],⟨areaIndex (1,2,4),true,(197257/500000)⟩⟩, .regular ⟨.polynomial 39,[284, 282, 22],⟨areaIndex (1,3,4),true,(313877/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[40, 13, 11],⟨areaIndex (1,4,5),true,(119487/250000)⟩⟩, .regular ⟨.polynomial 41,[12, 30, 47],⟨areaIndex (4,5,7),true,(154487/500000)⟩⟩,
   .regular ⟨.polynomial 4,[309, 8, 34, 3, 260],⟨areaIndex (1,2,5),true,(237449/1000000)⟩⟩, .regular ⟨.polynomial 42,[35, 276, 7, 278, 23],⟨areaIndex (0,2,7),true,(36259/250000)⟩⟩,
   .regular ⟨.polynomial 5,[10, 277, 46, 279, 24],⟨areaIndex (2,4,7),true,(170679/1000000)⟩⟩, .regular ⟨.polynomial 43,[10, 277, 8, 5, 251],⟨areaIndex (0,3,4),true,(166387/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[38, 274, 9, 41, 219],⟨areaIndex (0,5,8),true,(177623/1000000)⟩⟩, .regular ⟨.polynomial 8,[4, 275, 15, 42, 220],⟨areaIndex (1,5,8),true,(25731/100000)⟩⟩,
   .regular ⟨.polynomial 9,[14, 276, 43, 280, 221],⟨areaIndex (4,5,8),true,(101821/1000000)⟩⟩, .regular ⟨.polynomial 52,[294, 4, 292, 52, 27],⟨areaIndex (1,2,7),true,(6671/50000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(6671/50000)⟩, ⟨areaIndex (4,5,8),true,(101821/1000000)⟩, ⟨areaIndex (1,5,8),true,(25731/100000)⟩,
   ⟨areaIndex (0,5,8),true,(177623/1000000)⟩, ⟨areaIndex (0,3,4),true,(166387/1000000)⟩, ⟨areaIndex (2,4,7),true,(170679/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(36259/250000)⟩, ⟨areaIndex (1,2,5),true,(237449/1000000)⟩, ⟨areaIndex (4,5,7),true,(154487/500000)⟩,
   ⟨areaIndex (1,4,5),true,(119487/250000)⟩, ⟨areaIndex (1,3,4),true,(313877/1000000)⟩, ⟨areaIndex (1,2,4),true,(197257/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 46,[285, 50, 283, 9, 45, 293, 260],⟨areaIndex (5,7,8),true,(53357/500000)⟩⟩, .regular ⟨.polynomial 12,[18, 37, 279, 1, 46, 296, 23],⟨areaIndex (1,5,7),true,(231893/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 47, 282, 44, 307, 19, 255],⟨areaIndex (0,3,8),true,(34083/200000)⟩⟩, .regular ⟨.polynomial 14,[21, 286, 281, 3, 40, 288, 35],⟨areaIndex (2,3,7),true,(20733/100000)⟩⟩,
   .regular ⟨.polynomial 15,[317, 282, 309, 21, 18, 286, 269],⟨areaIndex (2,4,8),true,(173917/1000000)⟩⟩, .regular ⟨.polynomial 16,[20, 13, 18, 298, 320, 38, 261],⟨areaIndex (0,4,7),true,(36661/250000)⟩⟩,
   .regular ⟨.polynomial 17,[21, 7, 24, 311, 321, 286, 271],⟨areaIndex (1,4,8),true,(60559/500000)⟩⟩, .regular ⟨.polynomial 47,[13, 41, 290],⟨areaIndex (0,2,8),true,(94709/250000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 11, 286],⟨areaIndex (0,3,5),true,(220519/500000)⟩⟩, .regular ⟨.polynomial 20,[314, 12, 10],⟨areaIndex (0,4,5),true,(93111/250000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 46, 293],⟨areaIndex (1,2,8),true,(6769/20000)⟩⟩, .regular ⟨.polynomial 48,[296, 294, 10],⟨areaIndex (2,5,8),true,(146357/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(146357/500000)⟩, ⟨areaIndex (1,2,8),true,(6769/20000)⟩, ⟨areaIndex (0,4,5),true,(93111/250000)⟩,
   ⟨areaIndex (0,3,5),true,(220519/500000)⟩, ⟨areaIndex (0,2,8),true,(94709/250000)⟩, ⟨areaIndex (1,4,8),true,(60559/500000)⟩,
   ⟨areaIndex (0,4,7),true,(36661/250000)⟩, ⟨areaIndex (2,4,8),true,(173917/1000000)⟩, ⟨areaIndex (2,3,7),true,(20733/100000)⟩,
   ⟨areaIndex (0,3,8),true,(34083/200000)⟩, ⟨areaIndex (1,5,7),true,(231893/1000000)⟩, ⟨areaIndex (5,7,8),true,(53357/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 24,[290, 47, 11],⟨areaIndex (3,5,7),true,(5129/15625)⟩⟩, .support 50 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [2, 37] ⟨areaIndex (1,2,3),true,(30991/200000)⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (0,2,5),true,(93111/250000)⟩⟩, .regular ⟨.polynomial 28,[32],⟨areaIndex (3,4,5),false,(33951/125000)⟩⟩,
   .regular ⟨.polynomial 29,[32],⟨areaIndex (2,3,4),false,(29861/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[286, 13, 325, 23, 322, 12, 297],⟨areaIndex (4,7,8),true,(20331/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[286, 23, 12, 24, 30, 307, 297],⟨areaIndex (3,7,9),true,(137501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[283, 20, 22, 324, 34, 29, 37],⟨areaIndex (1,3,8),true,(17711/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[284, 21, 23, 325, 49, 313, 18],⟨areaIndex (1,7,8),true,(22487/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[285, 22, 24, 326, 329, 54, 8],⟨areaIndex (3,7,8),true,(129181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[282, 27, 315, 22, 49, 14, 327],⟨areaIndex (0,7,8),true,(141919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[48, 306, 2, 23, 33, 314, 303],⟨areaIndex (3,4,7),true,(5117/40000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(5117/40000)⟩, ⟨areaIndex (0,7,8),true,(141919/1000000)⟩, ⟨areaIndex (3,7,8),true,(129181/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(22487/200000)⟩, ⟨areaIndex (1,3,8),true,(17711/50000)⟩, ⟨areaIndex (3,7,9),true,(137501/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(20331/200000)⟩, ⟨areaIndex (2,3,4),false,(29861/100000)⟩, ⟨areaIndex (3,4,5),false,(33951/125000)⟩,
   ⟨areaIndex (0,2,5),true,(93111/250000)⟩, ⟨areaIndex (1,2,3),true,(30991/200000)⟩, ⟨areaIndex (3,5,7),true,(5129/15625)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[280, 302, 26, 4, 280],⟨areaIndex (1,5,8),false,(542951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[281, 303, 27, 5, 11, 42],⟨areaIndex (2,3,8),true,(137563/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[282, 304, 28, 6, 33, 249],⟨areaIndex (2,5,8),false,(475043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[250, 14, 312, 23, 344, 42, 342],⟨areaIndex (0,1,7),true,(457/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[251, 15, 313, 24, 11, 12],⟨areaIndex (3,4,7),false,(13091/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[252, 307, 17, 3, 346, 44, 344],⟨areaIndex (0,1,8),true,(39971/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[253, 308, 18, 4, 15, 21],⟨areaIndex (0,5,8),true,(45131/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[254, 309, 19, 5, 292, 290],⟨areaIndex (1,2,8),false,(669901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[255, 310, 20, 6, 18, 288],⟨areaIndex (1,3,8),false,(553199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[256, 311, 21, 7, 40, 51],⟨areaIndex (1,5,8),true,(258169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[257, 312, 22, 8, 257],⟨areaIndex (2,3,8),false,(260643/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[258, 313, 23, 9, 51, 317],⟨areaIndex (4,5,8),true,(101931/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(101931/1000000)⟩, ⟨areaIndex (2,3,8),false,(260643/500000)⟩, ⟨areaIndex (1,5,8),true,(258169/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(553199/1000000)⟩, ⟨areaIndex (1,2,8),false,(669901/1000000)⟩, ⟨areaIndex (0,5,8),true,(45131/250000)⟩,
   ⟨areaIndex (0,1,8),true,(39971/250000)⟩, ⟨areaIndex (3,4,7),false,(13091/50000)⟩, ⟨areaIndex (0,1,7),true,(457/4000)⟩,
   ⟨areaIndex (2,5,8),false,(475043/1000000)⟩, ⟨areaIndex (2,3,8),true,(137563/500000)⟩, ⟨areaIndex (1,5,8),false,(542951/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[9, 35, 319, 321, 21, 28],⟨areaIndex (0,2,7),true,(147079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 36, 320, 322, 53, 32],⟨areaIndex (2,4,7),true,(1071/6250)⟩⟩,
   .regular ⟨.polynomial 30,[17, 37],⟨areaIndex (1,3,5),true,(725999/1000000)⟩⟩, .regular ⟨.polynomial 31,[322, 17],⟨areaIndex (2,3,5),true,(729031/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[323, 22],⟨areaIndex (2,4,5),true,(140301/200000)⟩⟩, .regular ⟨.polynomial 33,[13, 349, 336],⟨areaIndex (0,1,3),true,(1201/4000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 19, 325],⟨areaIndex (0,2,8),true,(190999/500000)⟩⟩, .regular ⟨.polynomial 35,[40, 12, 321],⟨areaIndex (0,3,5),true,(443939/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[352, 347, 25],⟨areaIndex (0,3,9),true,(323501/1000000)⟩⟩, .regular ⟨.polynomial 37,[45, 338, 7],⟨areaIndex (1,2,4),true,(19889/50000)⟩⟩,
   .regular ⟨.polynomial 38,[46, 25, 329],⟨areaIndex (1,2,8),true,(67771/200000)⟩⟩, .regular ⟨.polynomial 39,[342, 340, 23],⟨areaIndex (1,3,4),true,(12557/40000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(12557/40000)⟩, ⟨areaIndex (1,2,8),true,(67771/200000)⟩, ⟨areaIndex (1,2,4),true,(19889/50000)⟩,
   ⟨areaIndex (0,3,9),true,(323501/1000000)⟩, ⟨areaIndex (0,3,5),true,(443939/1000000)⟩, ⟨areaIndex (0,2,8),true,(190999/500000)⟩,
   ⟨areaIndex (0,1,3),true,(1201/4000)⟩, ⟨areaIndex (2,4,5),true,(140301/200000)⟩, ⟨areaIndex (2,3,5),true,(729031/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(725999/1000000)⟩, ⟨areaIndex (2,4,7),true,(1071/6250)⟩, ⟨areaIndex (0,2,7),true,(147079/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 40,[41, 14, 12],⟨areaIndex (1,4,5),true,(240609/500000)⟩⟩, .regular ⟨.polynomial 41,[13, 31, 48],⟨areaIndex (4,5,7),true,(3103/10000)⟩⟩,
   .regular ⟨.polynomial 4,[367, 9, 35, 4, 318],⟨areaIndex (1,2,5),true,(48411/200000)⟩⟩, .regular ⟨.polynomial 42,[36, 334, 8, 336, 24],⟨areaIndex (0,2,7),true,(73849/500000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 335, 47, 337, 25],⟨areaIndex (2,4,7),true,(85691/500000)⟩⟩, .regular ⟨.polynomial 43,[11, 335, 9, 5, 309],⟨areaIndex (0,3,4),true,(168947/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[39, 332, 10, 42, 277],⟨areaIndex (0,5,8),true,(9073/50000)⟩⟩, .regular ⟨.polynomial 9,[14, 333, 43, 337, 278],⟨areaIndex (4,5,8),true,(101943/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[351, 3, 349, 52, 27],⟨areaIndex (1,2,7),true,(3363/25000)⟩⟩, .regular ⟨.polynomial 54,[10, 335, 37, 45, 22],⟨areaIndex (1,5,8),true,(64839/250000)⟩⟩,
   .regular ⟨.polynomial 46,[343, 51, 341, 9, 46, 351, 318],⟨areaIndex (5,7,8),true,(107283/1000000)⟩⟩, .regular ⟨.polynomial 12,[19, 38, 337, 2, 47, 354, 24],⟨areaIndex (1,5,7),true,(233463/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(233463/1000000)⟩, ⟨areaIndex (5,7,8),true,(107283/1000000)⟩, ⟨areaIndex (1,5,8),true,(64839/250000)⟩,
   ⟨areaIndex (1,2,7),true,(3363/25000)⟩, ⟨areaIndex (4,5,8),true,(101943/1000000)⟩, ⟨areaIndex (0,5,8),true,(9073/50000)⟩,
   ⟨areaIndex (0,3,4),true,(168947/1000000)⟩, ⟨areaIndex (2,4,7),true,(85691/500000)⟩, ⟨areaIndex (0,2,7),true,(73849/500000)⟩,
   ⟨areaIndex (1,2,5),true,(48411/200000)⟩, ⟨areaIndex (4,5,7),true,(3103/10000)⟩, ⟨areaIndex (1,4,5),true,(240609/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 13,[6, 48, 340, 45, 365, 20, 313],⟨areaIndex (0,3,8),true,(172293/1000000)⟩⟩, .regular ⟨.polynomial 14,[22, 344, 339, 4, 41, 346, 36],⟨areaIndex (2,3,7),true,(208067/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[375, 340, 367, 22, 19, 344, 327],⟨areaIndex (2,4,8),true,(174447/1000000)⟩⟩, .regular ⟨.polynomial 16,[21, 13, 19, 356, 378, 39, 319],⟨areaIndex (0,4,7),true,(147803/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[22, 8, 25, 369, 379, 344, 329],⟨areaIndex (1,4,8),true,(30329/250000)⟩⟩, .regular ⟨.polynomial 47,[13, 42, 348],⟨areaIndex (0,2,8),true,(382617/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 11, 344],⟨areaIndex (0,3,5),true,(446753/1000000)⟩⟩, .regular ⟨.polynomial 20,[372, 12, 11],⟨areaIndex (0,4,5),true,(376403/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[11, 47, 351],⟨areaIndex (1,2,8),true,(67991/200000)⟩⟩, .regular ⟨.polynomial 48,[354, 352, 10],⟨areaIndex (2,5,8),true,(293283/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[348, 48, 11],⟨areaIndex (3,5,7),true,(41183/125000)⟩⟩, .support 50 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [2, 38] ⟨areaIndex (1,2,3),true,(3903/25000)⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(3903/25000)⟩, ⟨areaIndex (3,5,7),true,(41183/125000)⟩, ⟨areaIndex (2,5,8),true,(293283/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(67991/200000)⟩, ⟨areaIndex (0,4,5),true,(376403/1000000)⟩, ⟨areaIndex (0,3,5),true,(446753/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(382617/1000000)⟩, ⟨areaIndex (1,4,8),true,(30329/250000)⟩, ⟨areaIndex (0,4,7),true,(147803/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(174447/1000000)⟩, ⟨areaIndex (2,3,7),true,(208067/1000000)⟩, ⟨areaIndex (0,3,8),true,(172293/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 27,[4],⟨areaIndex (0,2,5),true,(376403/1000000)⟩⟩, .regular ⟨.polynomial 28,[33],⟨areaIndex (3,4,5),false,(270969/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[33],⟨areaIndex (2,3,4),false,(59699/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[344, 13, 383, 23, 380, 12, 355],⟨areaIndex (4,7,8),true,(6357/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[344, 23, 12, 24, 31, 365, 355],⟨areaIndex (3,7,9),true,(13781/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[341, 21, 22, 382, 35, 29, 38],⟨areaIndex (1,3,8),true,(177239/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[342, 22, 23, 383, 50, 371, 18],⟨areaIndex (1,7,8),true,(112627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[343, 23, 24, 384, 387, 55, 8],⟨areaIndex (3,7,8),true,(12951/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[340, 27, 373, 23, 50, 14, 385],⟨areaIndex (0,7,8),true,(17811/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[49, 364, 2, 24, 33, 372, 361],⟨areaIndex (3,4,7),true,(15993/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[338, 360, 24, 4, 338],⟨areaIndex (1,5,8),false,(542693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[339, 361, 25, 5, 11, 43],⟨areaIndex (2,3,8),true,(137827/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(137827/500000)⟩, ⟨areaIndex (1,5,8),false,(542693/1000000)⟩, ⟨areaIndex (3,4,7),true,(15993/125000)⟩,
   ⟨areaIndex (0,7,8),true,(17811/125000)⟩, ⟨areaIndex (3,7,8),true,(12951/100000)⟩, ⟨areaIndex (1,7,8),true,(112627/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(177239/500000)⟩, ⟨areaIndex (3,7,9),true,(13781/100000)⟩, ⟨areaIndex (4,7,8),true,(6357/62500)⟩,
   ⟨areaIndex (2,3,4),false,(59699/200000)⟩, ⟨areaIndex (3,4,5),false,(270969/1000000)⟩, ⟨areaIndex (0,2,5),true,(376403/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[340, 362, 26, 6, 33, 307],⟨areaIndex (2,5,8),false,(237187/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[308, 14, 370, 23, 10, 11],⟨areaIndex (3,4,7),false,(10463/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[309, 364, 16, 2, 403, 44, 401],⟨areaIndex (0,1,8),true,(32003/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[310, 365, 17, 3, 14, 20],⟨areaIndex (0,5,8),true,(91527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[311, 366, 18, 4, 349, 347],⟨areaIndex (1,2,8),false,(13397/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[312, 367, 19, 5, 17, 345],⟨areaIndex (1,3,8),false,(276229/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[313, 368, 20, 6, 39, 51],⟨areaIndex (1,5,8),true,(129787/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[314, 369, 21, 7, 314],⟨areaIndex (2,3,8),false,(520717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[315, 370, 22, 8, 51, 374],⟨areaIndex (4,5,8),true,(102001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[8, 34, 376, 378, 20, 27],⟨areaIndex (0,2,7),true,(37201/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 35, 377, 379, 53, 31],⟨areaIndex (2,4,7),true,(10733/62500)⟩⟩, .regular ⟨.polynomial 30,[16, 36],⟨areaIndex (1,3,5),true,(18169/25000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(18169/25000)⟩, ⟨areaIndex (2,4,7),true,(10733/62500)⟩, ⟨areaIndex (0,2,7),true,(37201/250000)⟩,
   ⟨areaIndex (4,5,8),true,(102001/1000000)⟩, ⟨areaIndex (2,3,8),false,(520717/1000000)⟩, ⟨areaIndex (1,5,8),true,(129787/500000)⟩,
   ⟨areaIndex (1,3,8),false,(276229/500000)⟩, ⟨areaIndex (1,2,8),false,(13397/20000)⟩, ⟨areaIndex (0,5,8),true,(91527/500000)⟩,
   ⟨areaIndex (0,1,8),true,(32003/200000)⟩, ⟨areaIndex (3,4,7),false,(10463/40000)⟩, ⟨areaIndex (2,5,8),false,(237187/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 31,[379, 16],⟨areaIndex (2,3,5),true,(9117/12500)⟩⟩, .regular ⟨.polynomial 32,[380, 21],⟨areaIndex (2,4,5),true,(350781/500000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 17, 381],⟨areaIndex (0,2,8),true,(96073/250000)⟩⟩, .regular ⟨.polynomial 35,[38, 11, 377],⟨areaIndex (0,3,5),true,(448347/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[408, 403, 23],⟨areaIndex (0,3,9),true,(32381/100000)⟩⟩, .regular ⟨.polynomial 37,[44, 394, 6],⟨areaIndex (1,2,4),true,(24953/62500)⟩⟩,
   .regular ⟨.polynomial 38,[45, 23, 385],⟨areaIndex (1,2,8),true,(340147/1000000)⟩⟩, .regular ⟨.polynomial 39,[398, 396, 21],⟨areaIndex (1,3,4),true,(39243/125000)⟩⟩,
   .regular ⟨.polynomial 40,[39, 13, 11],⟨areaIndex (1,4,5),true,(482891/1000000)⟩⟩, .regular ⟨.polynomial 41,[12, 29, 46],⟨areaIndex (4,5,7),true,(77749/250000)⟩⟩,
   .regular ⟨.polynomial 4,[423, 8, 33, 4, 374],⟨areaIndex (1,2,5),true,(122237/500000)⟩⟩, .regular ⟨.polynomial 42,[34, 390, 8, 392, 22],⟨areaIndex (0,2,7),true,(37283/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(37283/250000)⟩, ⟨areaIndex (1,2,5),true,(122237/500000)⟩, ⟨areaIndex (4,5,7),true,(77749/250000)⟩,
   ⟨areaIndex (1,4,5),true,(482891/1000000)⟩, ⟨areaIndex (1,3,4),true,(39243/125000)⟩, ⟨areaIndex (1,2,8),true,(340147/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(24953/62500)⟩, ⟨areaIndex (0,3,9),true,(32381/100000)⟩, ⟨areaIndex (0,3,5),true,(448347/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(96073/250000)⟩, ⟨areaIndex (2,4,5),true,(350781/500000)⟩, ⟨areaIndex (2,3,5),true,(9117/12500)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 5,[10, 391, 45, 393, 23],⟨areaIndex (2,4,7),true,(171739/1000000)⟩⟩, .regular ⟨.polynomial 43,[67, 391, 9, 5, 365],⟨areaIndex (0,3,4),true,(170353/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[37, 388, 10, 40, 333],⟨areaIndex (0,5,8),true,(18357/100000)⟩⟩, .regular ⟨.polynomial 9,[13, 389, 41, 393, 334],⟨areaIndex (4,5,8),true,(102007/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[407, 3, 405, 50, 26],⟨areaIndex (1,2,7),true,(27007/200000)⟩⟩, .regular ⟨.polynomial 54,[10, 391, 35, 43, 21],⟨areaIndex (1,5,8),true,(130201/500000)⟩⟩,
   .regular ⟨.polynomial 46,[399, 49, 397, 9, 44, 407, 374],⟨areaIndex (5,7,8),true,(13447/125000)⟩⟩, .regular ⟨.polynomial 12,[18, 36, 393, 2, 45, 410, 23],⟨areaIndex (1,5,7),true,(58563/250000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 46, 396, 43, 421, 19, 369],⟨areaIndex (0,3,8),true,(173323/1000000)⟩⟩, .regular ⟨.polynomial 14,[21, 400, 395, 4, 39, 402, 34],⟨areaIndex (2,3,7),true,(208429/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[431, 396, 423, 21, 19, 400, 383],⟨areaIndex (2,4,8),true,(43681/250000)⟩⟩, .regular ⟨.polynomial 16,[77, 13, 19, 412, 434, 37, 375],⟨areaIndex (0,4,7),true,(14843/100000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(14843/100000)⟩, ⟨areaIndex (2,4,8),true,(43681/250000)⟩, ⟨areaIndex (2,3,7),true,(208429/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(173323/1000000)⟩, ⟨areaIndex (1,5,7),true,(58563/250000)⟩, ⟨areaIndex (5,7,8),true,(13447/125000)⟩,
   ⟨areaIndex (1,5,8),true,(130201/500000)⟩, ⟨areaIndex (1,2,7),true,(27007/200000)⟩, ⟨areaIndex (4,5,8),true,(102007/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(18357/100000)⟩, ⟨areaIndex (0,3,4),true,(170353/1000000)⟩, ⟨areaIndex (2,4,7),true,(171739/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 17,[78, 8, 24, 425, 435, 400, 385],⟨areaIndex (1,4,8),true,(60709/500000)⟩⟩, .regular ⟨.polynomial 47,[13, 40, 404],⟨areaIndex (0,2,8),true,(19231/50000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 11, 400],⟨areaIndex (0,3,5),true,(449893/1000000)⟩⟩, .regular ⟨.polynomial 20,[428, 12, 11],⟨areaIndex (0,4,5),true,(378577/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[11, 45, 407],⟨areaIndex (1,2,8),true,(170331/500000)⟩⟩, .regular ⟨.polynomial 48,[410, 408, 10],⟨areaIndex (2,5,8),true,(36697/125000)⟩⟩,
   .regular ⟨.polynomial 24,[404, 46, 11],⟨areaIndex (3,5,7),true,(165043/500000)⟩⟩, .support 50 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [2, 37] ⟨areaIndex (1,2,3),true,(156691/1000000)⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (0,2,5),true,(378577/1000000)⟩⟩, .regular ⟨.polynomial 28,[32],⟨areaIndex (3,4,5),false,(3383/12500)⟩⟩,
   .regular ⟨.polynomial 29,[32],⟨areaIndex (2,3,4),false,(149219/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[400, 13, 439, 23, 436, 12, 411],⟨areaIndex (4,7,8),true,(101741/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(101741/1000000)⟩, ⟨areaIndex (2,3,4),false,(149219/500000)⟩, ⟨areaIndex (3,4,5),false,(3383/12500)⟩,
   ⟨areaIndex (0,2,5),true,(378577/1000000)⟩, ⟨areaIndex (1,2,3),true,(156691/1000000)⟩, ⟨areaIndex (3,5,7),true,(165043/500000)⟩,
   ⟨areaIndex (2,5,8),true,(36697/125000)⟩, ⟨areaIndex (1,2,8),true,(170331/500000)⟩, ⟨areaIndex (0,4,5),true,(378577/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(449893/1000000)⟩, ⟨areaIndex (0,2,8),true,(19231/50000)⟩, ⟨areaIndex (1,4,8),true,(60709/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[400, 23, 12, 24, 31, 421, 411],⟨areaIndex (3,7,9),true,(137963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[397, 21, 22, 438, 91, 29, 37],⟨areaIndex (1,3,8),true,(354611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[398, 22, 23, 439, 106, 427, 18],⟨areaIndex (1,7,8),true,(28181/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[399, 23, 24, 440, 443, 53, 8],⟨areaIndex (3,7,8),true,(32421/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[396, 27, 429, 23, 49, 14, 441],⟨areaIndex (0,7,8),true,(35697/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[48, 420, 2, 24, 33, 428, 417],⟨areaIndex (3,4,7),true,(127953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[394, 416, 24, 4, 394],⟨areaIndex (1,5,8),false,(3391/6250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[395, 417, 25, 5, 11, 42],⟨areaIndex (2,3,8),true,(275923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[396, 418, 26, 6, 33, 363],⟨areaIndex (2,5,8),false,(18961/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[364, 14, 426, 23, 10, 11],⟨areaIndex (3,4,7),false,(5229/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[365, 420, 16, 2, 459, 100, 457],⟨areaIndex (0,1,8),true,(80041/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[366, 421, 17, 3, 14, 20],⟨areaIndex (0,5,8),true,(92219/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(92219/500000)⟩, ⟨areaIndex (0,1,8),true,(80041/500000)⟩, ⟨areaIndex (3,4,7),false,(5229/20000)⟩,
   ⟨areaIndex (2,5,8),false,(18961/40000)⟩, ⟨areaIndex (2,3,8),true,(275923/1000000)⟩, ⟨areaIndex (1,5,8),false,(3391/6250)⟩,
   ⟨areaIndex (3,4,7),true,(127953/1000000)⟩, ⟨areaIndex (0,7,8),true,(35697/250000)⟩, ⟨areaIndex (3,7,8),true,(32421/250000)⟩,
   ⟨areaIndex (1,7,8),true,(28181/250000)⟩, ⟨areaIndex (1,3,8),true,(354611/1000000)⟩, ⟨areaIndex (3,7,9),true,(137963/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[367, 422, 18, 4, 405, 403],⟨areaIndex (1,2,8),false,(669823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[368, 423, 19, 5, 17, 401],⟨areaIndex (1,3,8),false,(6901/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[369, 424, 20, 6, 369],⟨areaIndex (2,3,8),false,(65053/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[370, 425, 21, 7, 49, 429],⟨areaIndex (4,5,8),true,(102037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[7, 33, 431, 433, 19, 26],⟨areaIndex (0,2,7),true,(149733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 34, 432, 434, 51, 30],⟨areaIndex (2,4,7),true,(2149/12500)⟩⟩,
   .regular ⟨.polynomial 30,[15, 35],⟨areaIndex (1,3,5),true,(14543/20000)⟩⟩, .regular ⟨.polynomial 31,[434, 15],⟨areaIndex (2,3,5),true,(364767/500000)⟩⟩,
   .regular ⟨.polynomial 32,[435, 20],⟨areaIndex (2,4,5),true,(701591/1000000)⟩⟩, .regular ⟨.polynomial 34,[4, 16, 436],⟨areaIndex (0,2,8),true,(385521/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[37, 10, 432],⟨areaIndex (0,3,5),true,(450761/1000000)⟩⟩, .regular ⟨.polynomial 36,[463, 458, 22],⟨areaIndex (0,3,9),true,(323963/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(323963/1000000)⟩, ⟨areaIndex (0,3,5),true,(450761/1000000)⟩, ⟨areaIndex (0,2,8),true,(385521/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(701591/1000000)⟩, ⟨areaIndex (2,3,5),true,(364767/500000)⟩, ⟨areaIndex (1,3,5),true,(14543/20000)⟩,
   ⟨areaIndex (2,4,7),true,(2149/12500)⟩, ⟨areaIndex (0,2,7),true,(149733/1000000)⟩, ⟨areaIndex (4,5,8),true,(102037/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(65053/125000)⟩, ⟨areaIndex (1,3,8),false,(6901/12500)⟩, ⟨areaIndex (1,2,8),false,(669823/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 37,[43, 449, 6],⟨areaIndex (1,2,4),true,(79991/200000)⟩⟩, .regular ⟨.polynomial 38,[44, 22, 440],⟨areaIndex (1,2,8),true,(340759/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[453, 451, 20],⟨areaIndex (1,3,4),true,(313953/1000000)⟩⟩, .regular ⟨.polynomial 40,[38, 45, 11],⟨areaIndex (1,4,5),true,(483857/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 28, 45],⟨areaIndex (4,5,7),true,(155677/500000)⟩⟩, .regular ⟨.polynomial 4,[478, 8, 32, 4, 429],⟨areaIndex (1,2,5),true,(122883/500000)⟩⟩,
   .regular ⟨.polynomial 42,[33, 445, 8, 447, 21],⟨areaIndex (0,2,7),true,(14991/100000)⟩⟩, .regular ⟨.polynomial 5,[10, 446, 44, 448, 22],⟨areaIndex (2,4,7),true,(85963/500000)⟩⟩,
   .regular ⟨.polynomial 43,[122, 446, 9, 5, 420],⟨areaIndex (0,3,4),true,(171123/1000000)⟩⟩, .regular ⟨.polynomial 45,[36, 443, 10, 39, 388],⟨areaIndex (0,5,8),true,(184719/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[13, 444, 40, 448, 389],⟨areaIndex (4,5,8),true,(2551/25000)⟩⟩, .regular ⟨.polynomial 52,[462, 3, 460, 49, 25],⟨areaIndex (1,2,7),true,(27059/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(27059/200000)⟩, ⟨areaIndex (4,5,8),true,(2551/25000)⟩, ⟨areaIndex (0,5,8),true,(184719/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(171123/1000000)⟩, ⟨areaIndex (2,4,7),true,(85963/500000)⟩, ⟨areaIndex (0,2,7),true,(14991/100000)⟩,
   ⟨areaIndex (1,2,5),true,(122883/500000)⟩, ⟨areaIndex (4,5,7),true,(155677/500000)⟩, ⟨areaIndex (1,4,5),true,(483857/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(313953/1000000)⟩, ⟨areaIndex (1,2,8),true,(340759/1000000)⟩, ⟨areaIndex (1,2,4),true,(79991/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 54,[10, 446, 34, 42, 21],⟨areaIndex (1,5,8),true,(260933/1000000)⟩⟩, .regular ⟨.polynomial 46,[454, 48, 452, 9, 43, 462, 429],⟨areaIndex (5,7,8),true,(107739/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[18, 35, 448, 2, 44, 465, 23],⟨areaIndex (1,5,7),true,(7333/31250)⟩⟩, .regular ⟨.polynomial 13,[6, 45, 451, 42, 476, 19, 424],⟨areaIndex (0,3,8),true,(173883/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[21, 455, 450, 4, 38, 457, 33],⟨areaIndex (2,3,7),true,(41723/200000)⟩⟩, .regular ⟨.polynomial 15,[486, 451, 478, 21, 19, 455, 438],⟨areaIndex (2,4,8),true,(21859/125000)⟩⟩,
   .regular ⟨.polynomial 16,[132, 13, 19, 467, 489, 36, 430],⟨areaIndex (0,4,7),true,(74383/500000)⟩⟩, .regular ⟨.polynomial 17,[133, 8, 24, 480, 490, 455, 440],⟨areaIndex (1,4,8),true,(121471/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 39, 459],⟨areaIndex (0,2,8),true,(192849/500000)⟩⟩, .regular ⟨.polynomial 19,[5, 11, 455],⟨areaIndex (0,3,5),true,(225801/500000)⟩⟩,
   .regular ⟨.polynomial 20,[483, 12, 11],⟨areaIndex (0,4,5),true,(379759/1000000)⟩⟩, .regular ⟨.polynomial 53,[11, 44, 462],⟨areaIndex (1,2,8),true,(341019/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(341019/1000000)⟩, ⟨areaIndex (0,4,5),true,(379759/1000000)⟩, ⟨areaIndex (0,3,5),true,(225801/500000)⟩,
   ⟨areaIndex (0,2,8),true,(192849/500000)⟩, ⟨areaIndex (1,4,8),true,(121471/1000000)⟩, ⟨areaIndex (0,4,7),true,(74383/500000)⟩,
   ⟨areaIndex (2,4,8),true,(21859/125000)⟩, ⟨areaIndex (2,3,7),true,(41723/200000)⟩, ⟨areaIndex (0,3,8),true,(173883/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(7333/31250)⟩, ⟨areaIndex (5,7,8),true,(107739/1000000)⟩, ⟨areaIndex (1,5,8),true,(260933/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 48,[465, 463, 10],⟨areaIndex (2,5,8),true,(293739/1000000)⟩⟩, .regular ⟨.polynomial 24,[459, 45, 11],⟨areaIndex (3,5,7),true,(330423/1000000)⟩⟩,
   .support 50 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [2, 36] ⟨areaIndex (1,2,3),true,(78491/500000)⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (0,2,5),true,(379759/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[32],⟨areaIndex (3,4,5),false,(135233/500000)⟩⟩, .regular ⟨.polynomial 29,[32],⟨areaIndex (2,3,4),false,(298409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[455, 13, 494, 23, 491, 12, 466],⟨areaIndex (4,7,8),true,(101757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[455, 23, 12, 24, 31, 476, 466],⟨areaIndex (3,7,9),true,(69021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[452, 21, 22, 493, 146, 29, 37],⟨areaIndex (1,3,8),true,(8867/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[453, 22, 23, 494, 161, 482, 18],⟨areaIndex (1,7,8),true,(112773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[454, 23, 24, 495, 498, 52, 8],⟨areaIndex (3,7,8),true,(64889/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[451, 27, 484, 23, 48, 14, 496],⟨areaIndex (0,7,8),true,(35737/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(35737/250000)⟩, ⟨areaIndex (3,7,8),true,(64889/500000)⟩, ⟨areaIndex (1,7,8),true,(112773/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(8867/25000)⟩, ⟨areaIndex (3,7,9),true,(69021/500000)⟩, ⟨areaIndex (4,7,8),true,(101757/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(298409/1000000)⟩, ⟨areaIndex (3,4,5),false,(135233/500000)⟩, ⟨areaIndex (0,2,5),true,(379759/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(78491/500000)⟩, ⟨areaIndex (3,5,7),true,(330423/1000000)⟩, ⟨areaIndex (2,5,8),true,(293739/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[47, 475, 2, 24, 33, 483, 472],⟨areaIndex (3,4,7),true,(127957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[449, 471, 24, 4, 449],⟨areaIndex (1,5,8),false,(542491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[450, 472, 25, 5, 11, 42],⟨areaIndex (2,3,8),true,(8627/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[451, 473, 26, 6, 33, 418],⟨areaIndex (2,5,8),false,(473841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[419, 14, 481, 23, 10, 11],⟨areaIndex (3,4,7),false,(52277/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[420, 475, 16, 2, 514, 155, 512],⟨areaIndex (0,1,8),true,(160119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[421, 476, 17, 3, 14, 20],⟨areaIndex (0,5,8),true,(185193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[422, 477, 18, 4, 460, 458],⟨areaIndex (1,2,8),false,(669809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[423, 478, 19, 5, 17, 456],⟨areaIndex (1,3,8),false,(8623/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[424, 479, 20, 6, 424],⟨areaIndex (2,3,8),false,(520261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[425, 480, 21, 7, 49, 484],⟨areaIndex (4,5,8),true,(12757/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[7, 33, 486, 488, 19, 26],⟨areaIndex (0,2,7),true,(75117/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(75117/500000)⟩, ⟨areaIndex (4,5,8),true,(12757/125000)⟩, ⟨areaIndex (2,3,8),false,(520261/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(8623/15625)⟩, ⟨areaIndex (1,2,8),false,(669809/1000000)⟩, ⟨areaIndex (0,5,8),true,(185193/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(160119/1000000)⟩, ⟨areaIndex (3,4,7),false,(52277/200000)⟩, ⟨areaIndex (2,5,8),false,(473841/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(8627/31250)⟩, ⟨areaIndex (1,5,8),false,(542491/1000000)⟩, ⟨areaIndex (3,4,7),true,(127957/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 34, 487, 489, 51, 30],⟨areaIndex (2,4,7),true,(172021/1000000)⟩⟩, .regular ⟨.polynomial 30,[15, 35],⟨areaIndex (1,3,5),true,(363681/500000)⟩⟩,
   .regular ⟨.polynomial 31,[489, 15],⟨areaIndex (2,3,5),true,(182407/250000)⟩⟩, .regular ⟨.polynomial 32,[490, 20],⟨areaIndex (2,4,5),true,(701607/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 16, 491],⟨areaIndex (0,2,8),true,(193091/500000)⟩⟩, .regular ⟨.polynomial 35,[37, 10, 487],⟨areaIndex (0,3,5),true,(113019/250000)⟩⟩,
   .regular ⟨.polynomial 36,[518, 513, 22],⟨areaIndex (0,3,9),true,(162021/500000)⟩⟩, .regular ⟨.polynomial 37,[43, 504, 6],⟨areaIndex (1,2,4),true,(100079/250000)⟩⟩,
   .regular ⟨.polynomial 38,[44, 22, 495],⟨areaIndex (1,2,8),true,(85267/250000)⟩⟩, .regular ⟨.polynomial 39,[508, 506, 20],⟨areaIndex (1,3,4),true,(313957/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[38, 45, 11],⟨areaIndex (1,4,5),true,(24223/50000)⟩⟩, .regular ⟨.polynomial 41,[12, 28, 45],⟨areaIndex (4,5,7),true,(4868/15625)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(4868/15625)⟩, ⟨areaIndex (1,4,5),true,(24223/50000)⟩, ⟨areaIndex (1,3,4),true,(313957/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(85267/250000)⟩, ⟨areaIndex (1,2,4),true,(100079/250000)⟩, ⟨areaIndex (0,3,9),true,(162021/500000)⟩,
   ⟨areaIndex (0,3,5),true,(113019/250000)⟩, ⟨areaIndex (0,2,8),true,(193091/500000)⟩, ⟨areaIndex (2,4,5),true,(701607/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(182407/250000)⟩, ⟨areaIndex (1,3,5),true,(363681/500000)⟩, ⟨areaIndex (2,4,7),true,(172021/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 4,[533, 8, 32, 4, 484],⟨areaIndex (1,2,5),true,(246459/1000000)⟩⟩, .regular ⟨.polynomial 42,[33, 500, 8, 502, 21],⟨areaIndex (0,2,7),true,(150329/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[10, 501, 44, 503, 22],⟨areaIndex (2,4,7),true,(6881/40000)⟩⟩, .regular ⟨.polynomial 43,[177, 501, 9, 5, 475],⟨areaIndex (0,3,4),true,(171541/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[36, 498, 10, 39, 443],⟨areaIndex (0,5,8),true,(185347/1000000)⟩⟩, .regular ⟨.polynomial 9,[13, 499, 40, 503, 444],⟨areaIndex (4,5,8),true,(51029/500000)⟩⟩,
   .regular ⟨.polynomial 52,[517, 3, 515, 49, 25],⟨areaIndex (1,2,7),true,(13543/100000)⟩⟩, .regular ⟨.polynomial 54,[10, 501, 34, 42, 21],⟨areaIndex (1,5,8),true,(13061/50000)⟩⟩,
   .regular ⟨.polynomial 46,[509, 48, 507, 9, 43, 517, 484],⟨areaIndex (5,7,8),true,(107837/1000000)⟩⟩, .regular ⟨.polynomial 12,[18, 35, 503, 2, 44, 520, 23],⟨areaIndex (1,5,7),true,(29359/125000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 45, 506, 42, 531, 19, 479],⟨areaIndex (0,3,8),true,(174189/1000000)⟩⟩, .regular ⟨.polynomial 14,[21, 510, 505, 4, 38, 512, 33],⟨areaIndex (2,3,7),true,(26089/125000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(26089/125000)⟩, ⟨areaIndex (0,3,8),true,(174189/1000000)⟩, ⟨areaIndex (1,5,7),true,(29359/125000)⟩,
   ⟨areaIndex (5,7,8),true,(107837/1000000)⟩, ⟨areaIndex (1,5,8),true,(13061/50000)⟩, ⟨areaIndex (1,2,7),true,(13543/100000)⟩,
   ⟨areaIndex (4,5,8),true,(51029/500000)⟩, ⟨areaIndex (0,5,8),true,(185347/1000000)⟩, ⟨areaIndex (0,3,4),true,(171541/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(6881/40000)⟩, ⟨areaIndex (0,2,7),true,(150329/1000000)⟩, ⟨areaIndex (1,2,5),true,(246459/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 15,[541, 506, 533, 21, 19, 510, 493],⟨areaIndex (2,4,8),true,(21869/125000)⟩⟩, .regular ⟨.polynomial 16,[187, 13, 19, 522, 544, 36, 485],⟨areaIndex (0,4,7),true,(2979/20000)⟩⟩,
   .regular ⟨.polynomial 17,[188, 8, 24, 535, 545, 510, 495],⟨areaIndex (1,4,8),true,(121499/1000000)⟩⟩, .regular ⟨.polynomial 47,[13, 39, 514],⟨areaIndex (0,2,8),true,(386277/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 11, 510],⟨areaIndex (0,3,5),true,(56567/125000)⟩⟩, .regular ⟨.polynomial 20,[538, 12, 11],⟨areaIndex (0,4,5),true,(76081/200000)⟩⟩,
   .regular ⟨.polynomial 53,[11, 44, 517],⟨areaIndex (1,2,8),true,(341203/1000000)⟩⟩, .regular ⟨.polynomial 48,[520, 518, 10],⟨areaIndex (2,5,8),true,(293837/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[514, 45, 11],⟨areaIndex (3,5,7),true,(66123/200000)⟩⟩, .support 50 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [2, 36] ⟨areaIndex (1,2,3),true,(9821/62500)⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (0,2,5),true,(76081/200000)⟩⟩, .regular ⟨.polynomial 28,[32],⟨areaIndex (3,4,5),false,(67593/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(67593/250000)⟩, ⟨areaIndex (0,2,5),true,(76081/200000)⟩, ⟨areaIndex (1,2,3),true,(9821/62500)⟩,
   ⟨areaIndex (3,5,7),true,(66123/200000)⟩, ⟨areaIndex (2,5,8),true,(293837/1000000)⟩, ⟨areaIndex (1,2,8),true,(341203/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(76081/200000)⟩, ⟨areaIndex (0,3,5),true,(56567/125000)⟩, ⟨areaIndex (0,2,8),true,(386277/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(121499/1000000)⟩, ⟨areaIndex (0,4,7),true,(2979/20000)⟩, ⟨areaIndex (2,4,8),true,(21869/125000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 29,[32],⟨areaIndex (2,3,4),false,(298393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[510, 13, 549, 23, 546, 12, 521],⟨areaIndex (4,7,8),true,(50883/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[510, 23, 12, 24, 31, 531, 521],⟨areaIndex (3,7,9),true,(138083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[507, 21, 22, 548, 201, 29, 37],⟨areaIndex (1,3,8),true,(354717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[508, 22, 23, 549, 216, 537, 18],⟨areaIndex (1,7,8),true,(112799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[509, 23, 24, 550, 553, 52, 8],⟨areaIndex (3,7,8),true,(12983/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[506, 27, 539, 23, 48, 14, 551],⟨areaIndex (0,7,8),true,(71517/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[47, 530, 2, 24, 33, 538, 527],⟨areaIndex (3,4,7),true,(3199/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[504, 526, 24, 4, 10, 41],⟨areaIndex (2,3,8),true,(276139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[505, 527, 25, 5, 32, 472],⟨areaIndex (2,5,8),false,(236871/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[473, 13, 535, 22, 9, 10],⟨areaIndex (3,4,7),false,(5227/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[474, 529, 15, 2, 12, 18],⟨areaIndex (0,5,8),true,(185611/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(185611/1000000)⟩, ⟨areaIndex (3,4,7),false,(5227/20000)⟩, ⟨areaIndex (2,5,8),false,(236871/500000)⟩,
   ⟨areaIndex (2,3,8),true,(276139/1000000)⟩, ⟨areaIndex (3,4,7),true,(3199/25000)⟩, ⟨areaIndex (0,7,8),true,(71517/500000)⟩,
   ⟨areaIndex (3,7,8),true,(12983/100000)⟩, ⟨areaIndex (1,7,8),true,(112799/1000000)⟩, ⟨areaIndex (1,3,8),true,(354717/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(138083/1000000)⟩, ⟨areaIndex (4,7,8),true,(50883/500000)⟩, ⟨areaIndex (2,3,4),false,(298393/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[475, 530, 16, 3, 14, 508],⟨areaIndex (1,3,8),false,(551749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[476, 531, 17, 4, 476],⟨areaIndex (2,3,8),false,(520163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[477, 532, 18, 5, 46, 536],⟨areaIndex (4,5,8),true,(25517/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[5, 30, 538, 540, 16, 23],⟨areaIndex (0,2,7),true,(75253/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 31, 539, 541, 48, 27],⟨areaIndex (2,4,7),true,(43019/250000)⟩⟩, .regular ⟨.polynomial 30,[12, 32],⟨areaIndex (1,3,5),true,(363743/500000)⟩⟩,
   .regular ⟨.polynomial 31,[541, 12],⟨areaIndex (2,3,5),true,(9121/12500)⟩⟩, .regular ⟨.polynomial 32,[542, 17],⟨areaIndex (2,4,5),true,(43851/62500)⟩⟩,
   .regular ⟨.polynomial 34,[4, 13, 543],⟨areaIndex (0,2,8),true,(19327/50000)⟩⟩, .regular ⟨.polynomial 35,[34, 9, 539],⟨areaIndex (0,3,5),true,(283/625)⟩⟩,
   .regular ⟨.polynomial 36,[570, 565, 19],⟨areaIndex (0,3,9),true,(324083/1000000)⟩⟩, .regular ⟨.polynomial 37,[40, 556, 6],⟨areaIndex (1,2,4),true,(200253/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(200253/500000)⟩, ⟨areaIndex (0,3,9),true,(324083/1000000)⟩, ⟨areaIndex (0,3,5),true,(283/625)⟩,
   ⟨areaIndex (0,2,8),true,(19327/50000)⟩, ⟨areaIndex (2,4,5),true,(43851/62500)⟩, ⟨areaIndex (2,3,5),true,(9121/12500)⟩,
   ⟨areaIndex (1,3,5),true,(363743/500000)⟩, ⟨areaIndex (2,4,7),true,(43019/250000)⟩, ⟨areaIndex (0,2,7),true,(75253/500000)⟩,
   ⟨areaIndex (4,5,8),true,(25517/250000)⟩, ⟨areaIndex (2,3,8),false,(520163/1000000)⟩, ⟨areaIndex (1,3,8),false,(551749/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 38,[41, 19, 547],⟨areaIndex (1,2,8),true,(341229/1000000)⟩⟩, .regular ⟨.polynomial 39,[560, 558, 17],⟨areaIndex (1,3,4),true,(7849/25000)⟩⟩,
   .regular ⟨.polynomial 40,[35, 42, 11],⟨areaIndex (1,4,5),true,(484787/1000000)⟩⟩, .regular ⟨.polynomial 4,[584, 7, 28, 3, 535],⟨areaIndex (1,2,5),true,(49367/200000)⟩⟩,
   .regular ⟨.polynomial 42,[29, 551, 7, 553, 18],⟨areaIndex (0,2,7),true,(75279/500000)⟩⟩, .regular ⟨.polynomial 5,[9, 552, 40, 554, 19],⟨areaIndex (2,4,7),true,(86039/500000)⟩⟩,
   .regular ⟨.polynomial 43,[228, 552, 8, 4, 526],⟨areaIndex (0,3,4),true,(42943/250000)⟩⟩, .regular ⟨.polynomial 45,[32, 549, 9, 35, 494],⟨areaIndex (0,5,8),true,(5803/31250)⟩⟩,
   .regular ⟨.polynomial 9,[12, 550, 36, 554, 495],⟨areaIndex (4,5,8),true,(102069/1000000)⟩⟩, .regular ⟨.polynomial 52,[568, 3, 566, 45, 22],⟨areaIndex (1,2,7),true,(67751/500000)⟩⟩,
   .regular ⟨.polynomial 54,[9, 552, 30, 38, 20],⟨areaIndex (1,5,8),true,(52277/200000)⟩⟩, .regular ⟨.polynomial 46,[560, 44, 558, 8, 39, 568, 535],⟨areaIndex (5,7,8),true,(107891/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(107891/1000000)⟩, ⟨areaIndex (1,5,8),true,(52277/200000)⟩, ⟨areaIndex (1,2,7),true,(67751/500000)⟩,
   ⟨areaIndex (4,5,8),true,(102069/1000000)⟩, ⟨areaIndex (0,5,8),true,(5803/31250)⟩, ⟨areaIndex (0,3,4),true,(42943/250000)⟩,
   ⟨areaIndex (2,4,7),true,(86039/500000)⟩, ⟨areaIndex (0,2,7),true,(75279/500000)⟩, ⟨areaIndex (1,2,5),true,(49367/200000)⟩,
   ⟨areaIndex (1,4,5),true,(484787/1000000)⟩, ⟨areaIndex (1,3,4),true,(7849/25000)⟩, ⟨areaIndex (1,2,8),true,(341229/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 12,[17, 31, 554, 2, 40, 571, 22],⟨areaIndex (1,5,7),true,(117497/500000)⟩⟩, .regular ⟨.polynomial 13,[6, 41, 557, 38, 582, 18, 530],⟨areaIndex (0,3,8),true,(87179/500000)⟩⟩,
   .regular ⟨.polynomial 15,[591, 556, 583, 19, 17, 560, 543],⟨areaIndex (2,4,8),true,(34999/200000)⟩⟩, .regular ⟨.polynomial 47,[10, 32, 562],⟨areaIndex (0,2,8),true,(12081/31250)⟩⟩,
   .regular ⟨.polynomial 19,[2, 8, 558],⟨areaIndex (0,3,5),true,(226527/500000)⟩⟩, .regular ⟨.polynomial 20,[586, 9, 8],⟨areaIndex (0,4,5),true,(76153/200000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 575, 12],⟨areaIndex (1,2,4),true,(20029/50000)⟩⟩, .regular ⟨.polynomial 53,[9, 38, 566],⟨areaIndex (1,2,8),true,(341301/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[569, 567, 8],⟨areaIndex (2,5,8),true,(293891/1000000)⟩⟩, .regular ⟨.polynomial 24,[563, 39, 9],⟨areaIndex (3,5,7),true,(330721/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[13, 44, 10],⟨areaIndex (4,5,7),true,(155863/500000)⟩⟩, .support 50 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [3, 34] ⟨areaIndex (1,2,3),true,(78611/500000)⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(78611/500000)⟩, ⟨areaIndex (4,5,7),true,(155863/500000)⟩, ⟨areaIndex (3,5,7),true,(330721/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(293891/1000000)⟩, ⟨areaIndex (1,2,8),true,(341301/1000000)⟩, ⟨areaIndex (1,2,4),true,(20029/50000)⟩,
   ⟨areaIndex (0,4,5),true,(76153/200000)⟩, ⟨areaIndex (0,3,5),true,(226527/500000)⟩, ⟨areaIndex (0,2,8),true,(12081/31250)⟩,
   ⟨areaIndex (2,4,8),true,(34999/200000)⟩, ⟨areaIndex (0,3,8),true,(87179/500000)⟩, ⟨areaIndex (1,5,7),true,(117497/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 27,[6],⟨areaIndex (0,2,5),true,(76153/200000)⟩⟩, .regular ⟨.polynomial 28,[30],⟨areaIndex (3,4,5),false,(3379/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[554, 17, 18, 595, 248, 24, 32],⟨areaIndex (1,3,8),true,(354739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[555, 18, 19, 596, 263, 584, 14],⟨areaIndex (1,7,8),true,(56407/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[548, 570, 17, 1, 4, 33],⟨areaIndex (2,3,8),true,(138091/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[549, 571, 18, 2, 25, 516],⟨areaIndex (2,5,8),false,(236843/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[517, 572, 9, 1, 5, 13],⟨areaIndex (0,5,8),true,(185843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 19, 578, 580, 35, 16],⟨areaIndex (2,4,7),true,(172107/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(172107/1000000)⟩, ⟨areaIndex (0,5,8),true,(185843/1000000)⟩, ⟨areaIndex (2,5,8),false,(236843/500000)⟩,
   ⟨areaIndex (2,3,8),true,(138091/500000)⟩, ⟨areaIndex (1,7,8),true,(56407/500000)⟩, ⟨areaIndex (1,3,8),true,(354739/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(3379/12500)⟩, ⟨areaIndex (0,2,5),true,(76153/200000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(76153/200000)⟩, ⟨areaIndex (0,2,8),true,(12081/31250)⟩, ⟨areaIndex (0,3,5),true,(226527/500000)⟩,
   ⟨areaIndex (0,3,9),true,(324083/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(185843/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(20029/50000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,7),true,(67751/500000)⟩, ⟨areaIndex (1,2,8),true,(341301/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(117497/500000)⟩, ⟨areaIndex (1,7,8),true,(56407/500000)⟩, ⟨areaIndex (2,3,5),true,(9121/12500)⟩,
   ⟨areaIndex (2,4,5),true,(43851/62500)⟩, ⟨areaIndex (2,4,7),true,(172107/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(3379/12500)⟩, ⟨areaIndex (3,5,7),true,(330721/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(155863/500000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hsub : exported.all (state45.contains) = true := by decide +kernel
  intro e he
  exact hb46 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppmmStage0
