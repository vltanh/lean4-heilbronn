module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmppppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppmpStage0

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
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(94978837/100000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,8),false,(345193393269/500000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,8,9),false,(384973/500000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(30341617029/40000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(1505911309/2000000000)⟩, ⟨areaIndex (0,1,3),false,(76997384467/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(2951663/20000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(13056495983/100000000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(53991/100000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (2951663/20000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (13056495983/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨7,1,4,5,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 7 2 3 4 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 7 2 4 5 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 8 2 3 4 5

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 5 0 3 4 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 7 1 3 5 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 7 1 4 5 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 7 8 2 3 4 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,1,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,3,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,4,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (4,5,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def terms23 : SignedPoly := [((1),[(1,2,8),(1,4,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms24 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms25 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,3,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,3,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (1,2,8) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,4,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (3,5,7) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨8,1,2,4,5⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 2 5 0 3 4 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,1,4,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 2 5 0 4 7 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨2,0,1,5,8⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,3,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,2,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 26],⟨areaIndex (4,7,8),false,(281727/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 35, 21],⟨areaIndex (1,5,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 29, 22],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 3,[60, 39, 59, 45, 18],⟨areaIndex (1,2,5),true,(24301/250000)⟩⟩,
   .regular ⟨.polynomial 4,[60, 33, 51, 0, 6],⟨areaIndex (0,2,5),true,(51987/500000)⟩⟩, .regular ⟨.polynomial 5,[1, 25, 41, 32, 5],⟨areaIndex (1,5,8),true,(22989/100000)⟩⟩,
   .regular ⟨.polynomial 6,[35, 28, 33, 31, 7],⟨areaIndex (4,5,8),true,(11909/125000)⟩⟩, .regular ⟨.polynomial 7,[42, 25, 40, 28, 6],⟨areaIndex (1,5,7),true,(122799/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[60, 1, 53, 35, 5],⟨areaIndex (0,5,8),true,(103081/1000000)⟩⟩, .regular ⟨.polynomial 9,[41, 1, 34, 50, 40, 44, 9],⟨areaIndex (1,3,7),true,(49759/500000)⟩⟩,
   .regular ⟨.polynomial 10,[39, 43, 3, 51, 37, 45, 7],⟨areaIndex (1,5,7),true,(48741/250000)⟩⟩, .regular ⟨.polynomial 11,[43, 5, 36, 51, 42, 45, 11],⟨areaIndex (1,3,8),true,(279949/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(279949/1000000)⟩, ⟨areaIndex (1,5,7),true,(48741/250000)⟩, ⟨areaIndex (1,3,7),true,(49759/500000)⟩,
   ⟨areaIndex (0,5,8),true,(103081/1000000)⟩, ⟨areaIndex (1,5,7),true,(122799/1000000)⟩, ⟨areaIndex (4,5,8),true,(11909/125000)⟩,
   ⟨areaIndex (1,5,8),true,(22989/100000)⟩, ⟨areaIndex (0,2,5),true,(51987/500000)⟩, ⟨areaIndex (1,2,5),true,(24301/250000)⟩,
   ⟨areaIndex (2,4,8),false,(509577/1000000)⟩, ⟨areaIndex (1,5,8),false,(509577/1000000)⟩, ⟨areaIndex (4,7,8),false,(281727/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[62, 39, 36, 7, 57, 43, 12],⟨areaIndex (0,3,8),true,(125501/1000000)⟩⟩, .regular ⟨.polynomial 13,[50, 39, 35, 54, 1, 41, 11],⟨areaIndex (2,3,7),true,(97361/500000)⟩⟩,
   .regular ⟨.polynomial 14,[50, 40, 7, 55, 48, 42, 12],⟨areaIndex (2,4,7),true,(48741/250000)⟩⟩, .regular ⟨.polynomial 15,[47, 33, 40, 41, 46, 34, 15],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩,
   .regular ⟨.polynomial 16,[71, 65, 6],⟨areaIndex (0,1,3),true,(142759/500000)⟩⟩, .regular ⟨.polynomial 17,[4, 8, 39],⟨areaIndex (0,3,5),true,(160791/500000)⟩⟩,
   .regular ⟨.polynomial 18,[63, 9, 11],⟨areaIndex (0,4,5),true,(291353/1000000)⟩⟩, .regular ⟨.polynomial 19,[22, 13, 41],⟨areaIndex (1,3,8),false,(667281/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[22, 14, 13],⟨areaIndex (1,4,8),false,(111283/200000)⟩⟩, .regular ⟨.polynomial 21,[43, 5, 39],⟨areaIndex (3,5,7),true,(56303/200000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 41, 40],⟨areaIndex (4,5,7),true,(35159/125000)⟩⟩, .support 23 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [63, 2] ⟨areaIndex (1,2,4),true,(509/4000)⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(509/4000)⟩, ⟨areaIndex (4,5,7),true,(35159/125000)⟩, ⟨areaIndex (3,5,7),true,(56303/200000)⟩,
   ⟨areaIndex (1,4,8),false,(111283/200000)⟩, ⟨areaIndex (1,3,8),false,(667281/1000000)⟩, ⟨areaIndex (0,4,5),true,(291353/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(160791/500000)⟩, ⟨areaIndex (0,1,3),true,(142759/500000)⟩, ⟨areaIndex (3,7,8),true,(19103/200000)⟩,
   ⟨areaIndex (2,4,7),true,(48741/250000)⟩, ⟨areaIndex (2,3,7),true,(97361/500000)⟩, ⟨areaIndex (0,3,8),true,(125501/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.support 24 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [64, 4] ⟨areaIndex (1,2,3),true,(48507/500000)⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (0,2,5),true,(291353/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[51],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[43, 17, 76, 82, 72, 61, 51],⟨areaIndex (4,7,8),true,(23093/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[42, 13, 74, 81, 76, 58, 51],⟨areaIndex (3,7,9),true,(67067/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[41, 55, 73, 82, 79, 61, 53],⟨areaIndex (3,4,7),true,(50361/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[40, 23, 21, 75, 79, 0, 8],⟨areaIndex (3,7,8),true,(116621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[39, 48, 74, 75, 88, 71, 70],⟨areaIndex (1,2,7),true,(57733/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[36, 58, 65, 0, 70, 64, 56],⟨areaIndex (3,4,7),true,(103777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[35, 26, 27, 67, 8, 65, 64],⟨areaIndex (2,3,8),true,(291529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[7, 12, 62, 20, 91, 17, 90],⟨areaIndex (0,1,7),true,(112739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[8, 57, 62, 1, 9, 17],⟨areaIndex (0,5,8),true,(25759/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(25759/200000)⟩, ⟨areaIndex (0,1,7),true,(112739/1000000)⟩, ⟨areaIndex (2,3,8),true,(291529/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(103777/1000000)⟩, ⟨areaIndex (1,2,7),true,(57733/500000)⟩, ⟨areaIndex (3,7,8),true,(116621/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(50361/500000)⟩, ⟨areaIndex (3,7,9),true,(67067/500000)⟩, ⟨areaIndex (4,7,8),true,(23093/200000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(291353/1000000)⟩, ⟨areaIndex (1,2,3),true,(48507/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[9, 58, 63, 2, 87, 47, 45],⟨areaIndex (0,8,9),false,(751749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[10, 59, 64, 3, 44, 42],⟨areaIndex (1,2,8),false,(671139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[11, 60, 65, 4, 13, 41],⟨areaIndex (1,3,8),false,(17941/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[12, 61, 66, 5, 15, 77, 41],⟨areaIndex (1,4,8),false,(461559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[13, 62, 67, 6, 72, 40],⟨areaIndex (2,4,8),false,(483577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[14, 63, 68, 7, 70, 66],⟨areaIndex (4,5,8),true,(99767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[42, 19, 70, 27, 96, 16],⟨areaIndex (0,2,7),true,(12139/100000)⟩⟩, .regular ⟨.polynomial 27,[69, 12],⟨areaIndex (2,3,5),true,(716471/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[70, 16],⟨areaIndex (2,4,5),true,(143063/200000)⟩⟩, .regular ⟨.polynomial 28,[32, 9, 67],⟨areaIndex (0,3,5),true,(10853/31250)⟩⟩,
   .regular ⟨.polynomial 29,[95, 89, 17],⟨areaIndex (0,3,9),true,(160067/500000)⟩⟩, .regular ⟨.polynomial 30,[15, 80, 73],⟨areaIndex (1,2,8),true,(150733/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(150733/500000)⟩, ⟨areaIndex (0,3,9),true,(160067/500000)⟩, ⟨areaIndex (0,3,5),true,(10853/31250)⟩,
   ⟨areaIndex (2,4,5),true,(143063/200000)⟩, ⟨areaIndex (2,3,5),true,(716471/1000000)⟩, ⟨areaIndex (0,2,7),true,(12139/100000)⟩,
   ⟨areaIndex (4,5,8),true,(99767/1000000)⟩, ⟨areaIndex (2,4,8),false,(483577/1000000)⟩, ⟨areaIndex (1,4,8),false,(461559/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(17941/31250)⟩, ⟨areaIndex (1,2,8),false,(671139/1000000)⟩, ⟨areaIndex (0,8,9),false,(751749/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 1,[50, 82, 6],⟨areaIndex (1,5,8),false,(50281/100000)⟩⟩, .regular ⟨.polynomial 31,[84, 82, 21],⟨areaIndex (1,4,8),true,(60293/200000)⟩⟩,
   .regular ⟨.polynomial 32,[72, 19, 68],⟨areaIndex (3,5,7),true,(302621/1000000)⟩⟩, .regular ⟨.polynomial 33,[25, 73, 5, 78, 24],⟨areaIndex (0,5,8),true,(2136/15625)⟩⟩,
   .regular ⟨.polynomial 6,[7, 74, 79, 77, 25],⟨areaIndex (4,5,8),true,(1593/15625)⟩⟩, .regular ⟨.polynomial 34,[5, 0, 3, 80, 12],⟨areaIndex (1,5,8),true,(14843/62500)⟩⟩,
   .regular ⟨.polynomial 9,[86, 43, 79, 22, 10, 89, 54],⟨areaIndex (1,3,7),true,(113953/1000000)⟩⟩, .regular ⟨.polynomial 10,[10, 88, 2, 23, 82, 90, 14],⟨areaIndex (1,5,7),true,(215567/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[106, 84, 23, 30, 105, 11, 29],⟨areaIndex (0,4,7),true,(30017/250000)⟩⟩, .regular ⟨.polynomial 12,[107, 84, 81, 31, 102, 13, 57],⟨areaIndex (0,3,8),true,(147639/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[94, 84, 5, 26, 8, 86, 9],⟨areaIndex (2,4,7),true,(103767/500000)⟩⟩, .regular ⟨.polynomial 36,[24, 2, 94],⟨areaIndex (0,1,4),true,(325807/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(325807/1000000)⟩, ⟨areaIndex (2,4,7),true,(103767/500000)⟩, ⟨areaIndex (0,3,8),true,(147639/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(30017/250000)⟩, ⟨areaIndex (1,5,7),true,(215567/1000000)⟩, ⟨areaIndex (1,3,7),true,(113953/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(14843/62500)⟩, ⟨areaIndex (4,5,8),true,(1593/15625)⟩, ⟨areaIndex (0,5,8),true,(2136/15625)⟩,
   ⟨areaIndex (3,5,7),true,(302621/1000000)⟩, ⟨areaIndex (1,4,8),true,(60293/200000)⟩, ⟨areaIndex (1,5,8),false,(50281/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 17,[2, 8, 82],⟨areaIndex (0,3,5),true,(377343/1000000)⟩⟩, .regular ⟨.polynomial 18,[106, 9, 8],⟨areaIndex (0,4,5),true,(41457/125000)⟩⟩,
   .regular ⟨.polynomial 20,[64, 12, 9],⟨areaIndex (1,5,8),false,(5977/12500)⟩⟩, .regular ⟨.polynomial 22,[10, 35, 81],⟨areaIndex (4,5,7),true,(310417/1000000)⟩⟩,
   .support 23 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [16, 24] ⟨areaIndex (1,2,4),true,(3309/20000)⟩, .support 24 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [17, 26] ⟨areaIndex (1,2,3),true,(132281/1000000)⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (0,2,5),true,(41457/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[83, 12, 116, 32, 112, 17, 91],⟨areaIndex (4,7,8),true,(118179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[82, 9, 11, 25, 21, 98, 91],⟨areaIndex (3,7,9),true,(14647/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[79, 16, 17, 114, 118, 36, 18],⟨areaIndex (3,7,8),true,(120023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[33, 87, 113, 114, 127, 22, 109],⟨areaIndex (1,2,7),true,(118789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[33, 97, 104, 0, 109, 103, 95],⟨areaIndex (3,4,7),true,(52043/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(52043/500000)⟩, ⟨areaIndex (1,2,7),true,(118789/1000000)⟩, ⟨areaIndex (3,7,8),true,(120023/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(14647/100000)⟩, ⟨areaIndex (4,7,8),true,(118179/1000000)⟩, ⟨areaIndex (0,2,5),true,(41457/125000)⟩,
   ⟨areaIndex (1,2,3),true,(132281/1000000)⟩, ⟨areaIndex (1,2,4),true,(3309/20000)⟩, ⟨areaIndex (4,5,7),true,(310417/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(5977/12500)⟩, ⟨areaIndex (0,4,5),true,(41457/125000)⟩, ⟨areaIndex (0,3,5),true,(377343/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[74, 19, 18, 22, 6, 104, 28],⟨areaIndex (2,3,8),true,(162267/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[46, 95, 100, 0, 6, 12],⟨areaIndex (0,5,8),true,(469/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[47, 96, 101, 1, 8, 77],⟨areaIndex (1,3,8),false,(8914/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[48, 97, 102, 2, 10, 113, 77],⟨areaIndex (1,4,8),false,(228821/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[76, 12, 104, 17, 133, 16, 132],⟨areaIndex (0,1,7),true,(117559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[77, 13, 105, 18, 131, 10],⟨areaIndex (0,2,7),true,(16879/125000)⟩⟩,
   .regular ⟨.polynomial 27,[104, 8],⟨areaIndex (2,3,5),true,(719873/1000000)⟩⟩, .regular ⟨.polynomial 0,[105, 11],⟨areaIndex (2,4,5),true,(718029/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[22, 6, 102],⟨areaIndex (0,3,5),true,(390719/1000000)⟩⟩, .regular ⟨.polynomial 29,[130, 124, 12],⟨areaIndex (0,3,9),true,(33247/100000)⟩⟩,
   .regular ⟨.polynomial 30,[11, 115, 108],⟨areaIndex (1,2,8),true,(304789/1000000)⟩⟩, .regular ⟨.polynomial 31,[118, 116, 15],⟨areaIndex (1,4,8),true,(304179/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(304179/1000000)⟩, ⟨areaIndex (1,2,8),true,(304789/1000000)⟩, ⟨areaIndex (0,3,9),true,(33247/100000)⟩,
   ⟨areaIndex (0,3,5),true,(390719/1000000)⟩, ⟨areaIndex (2,4,5),true,(718029/1000000)⟩, ⟨areaIndex (2,3,5),true,(719873/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(16879/125000)⟩, ⟨areaIndex (0,1,7),true,(117559/1000000)⟩, ⟨areaIndex (1,4,8),false,(228821/500000)⟩,
   ⟨areaIndex (1,3,8),false,(8914/15625)⟩, ⟨areaIndex (0,5,8),true,(469/3125)⟩, ⟨areaIndex (2,3,8),true,(162267/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 32,[106, 14, 102],⟨areaIndex (3,5,7),true,(306023/1000000)⟩⟩, .regular ⟨.polynomial 33,[18, 107, 4, 112, 58],⟨areaIndex (0,5,8),true,(77097/500000)⟩⟩,
   .regular ⟨.polynomial 6,[6, 108, 113, 111, 59],⟨areaIndex (4,5,8),true,(102231/1000000)⟩⟩, .regular ⟨.polynomial 34,[4, 0, 3, 114, 46],⟨areaIndex (1,5,8),true,(23993/100000)⟩⟩,
   .regular ⟨.polynomial 9,[120, 32, 113, 17, 9, 123, 88],⟨areaIndex (1,3,7),true,(11743/100000)⟩⟩, .regular ⟨.polynomial 10,[9, 122, 2, 18, 116, 124, 48],⟨areaIndex (1,5,7),true,(108429/500000)⟩⟩,
   .regular ⟨.polynomial 35,[140, 118, 18, 23, 139, 10, 63],⟨areaIndex (0,4,7),true,(125071/1000000)⟩⟩, .regular ⟨.polynomial 12,[141, 118, 115, 24, 136, 12, 91],⟨areaIndex (0,3,8),true,(152249/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[1, 119, 24, 25, 137, 120, 92],⟨areaIndex (0,7,8),true,(23463/250000)⟩⟩, .regular ⟨.polynomial 14,[129, 119, 6, 22, 9, 121, 30],⟨areaIndex (2,4,7),true,(109769/500000)⟩⟩,
   .regular ⟨.polynomial 36,[17, 3, 129],⟨areaIndex (0,1,4),true,(33563/100000)⟩⟩, .regular ⟨.polynomial 17,[3, 9, 117],⟨areaIndex (0,3,5),true,(399443/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(399443/1000000)⟩, ⟨areaIndex (0,1,4),true,(33563/100000)⟩, ⟨areaIndex (2,4,7),true,(109769/500000)⟩,
   ⟨areaIndex (0,7,8),true,(23463/250000)⟩, ⟨areaIndex (0,3,8),true,(152249/1000000)⟩, ⟨areaIndex (0,4,7),true,(125071/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(108429/500000)⟩, ⟨areaIndex (1,3,7),true,(11743/100000)⟩, ⟨areaIndex (1,5,8),true,(23993/100000)⟩,
   ⟨areaIndex (4,5,8),true,(102231/1000000)⟩, ⟨areaIndex (0,5,8),true,(77097/500000)⟩, ⟨areaIndex (3,5,7),true,(306023/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 18,[141, 10, 9],⟨areaIndex (0,4,5),true,(13977/40000)⟩⟩, .regular ⟨.polynomial 20,[99, 13, 10],⟨areaIndex (1,5,8),false,(475167/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 30, 116],⟨areaIndex (4,5,7),true,(31341/100000)⟩⟩, .support 23 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [16, 23] ⟨areaIndex (1,2,4),true,(4211/25000)⟩,
   .support 24 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [17, 25] ⟨areaIndex (1,2,3),true,(134817/1000000)⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (0,2,5),true,(13977/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[118, 13, 151, 25, 147, 18, 126],⟨areaIndex (4,7,8),true,(59253/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[117, 9, 12, 25, 21, 133, 126],⟨areaIndex (3,7,9),true,(76317/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[114, 17, 18, 149, 153, 32, 19],⟨areaIndex (3,7,8),true,(24147/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[68, 122, 148, 12, 162, 22, 144],⟨areaIndex (1,2,7),true,(149/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[108, 19, 18, 22, 163, 120, 119],⟨areaIndex (0,2,8),false,(366051/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[109, 20, 19, 23, 6, 139, 28],⟨areaIndex (2,3,8),true,(40981/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(40981/125000)⟩, ⟨areaIndex (0,2,8),false,(366051/500000)⟩, ⟨areaIndex (1,2,7),true,(149/1250)⟩,
   ⟨areaIndex (3,7,8),true,(24147/200000)⟩, ⟨areaIndex (3,7,9),true,(76317/500000)⟩, ⟨areaIndex (4,7,8),true,(59253/500000)⟩,
   ⟨areaIndex (0,2,5),true,(13977/40000)⟩, ⟨areaIndex (1,2,3),true,(134817/1000000)⟩, ⟨areaIndex (1,2,4),true,(4211/25000)⟩,
   ⟨areaIndex (4,5,7),true,(31341/100000)⟩, ⟨areaIndex (1,5,8),false,(475167/1000000)⟩, ⟨areaIndex (0,4,5),true,(13977/40000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[81, 130, 135, 0, 6, 12],⟨areaIndex (0,5,8),true,(1587/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[82, 131, 136, 1, 8, 112],⟨areaIndex (1,3,8),false,(142559/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[83, 132, 137, 2, 10, 148, 112],⟨areaIndex (1,4,8),false,(57167/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[111, 12, 139, 17, 168, 16, 167],⟨areaIndex (0,1,7),true,(23719/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[112, 13, 140, 18, 166, 10],⟨areaIndex (0,2,7),true,(143973/1000000)⟩⟩, .regular ⟨.polynomial 27,[139, 8],⟨areaIndex (2,3,5),true,(144117/200000)⟩⟩,
   .regular ⟨.polynomial 0,[140, 11],⟨areaIndex (2,4,5),true,(179589/250000)⟩⟩, .regular ⟨.polynomial 28,[23, 6, 137],⟨areaIndex (0,3,5),true,(403949/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[165, 159, 12],⟨areaIndex (0,3,9),true,(169317/500000)⟩⟩, .regular ⟨.polynomial 30,[11, 150, 143],⟨areaIndex (1,2,8),true,(763/2500)⟩⟩,
   .regular ⟨.polynomial 31,[153, 151, 15],⟨areaIndex (1,4,8),true,(152253/500000)⟩⟩, .regular ⟨.polynomial 32,[141, 14, 137],⟨areaIndex (3,5,7),true,(61347/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(61347/200000)⟩, ⟨areaIndex (1,4,8),true,(152253/500000)⟩, ⟨areaIndex (1,2,8),true,(763/2500)⟩,
   ⟨areaIndex (0,3,9),true,(169317/500000)⟩, ⟨areaIndex (0,3,5),true,(403949/1000000)⟩, ⟨areaIndex (2,4,5),true,(179589/250000)⟩,
   ⟨areaIndex (2,3,5),true,(144117/200000)⟩, ⟨areaIndex (0,2,7),true,(143973/1000000)⟩, ⟨areaIndex (0,1,7),true,(23719/200000)⟩,
   ⟨areaIndex (1,4,8),false,(57167/125000)⟩, ⟨areaIndex (1,3,8),false,(142559/250000)⟩, ⟨areaIndex (0,5,8),true,(1587/10000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 38,[177, 147, 18, 2, 13],⟨areaIndex (1,2,5),true,(18111/100000)⟩⟩, .regular ⟨.polynomial 33,[19, 143, 5, 148, 94],⟨areaIndex (0,5,8),true,(80043/500000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 35, 158, 149, 122],⟨areaIndex (1,5,8),true,(120319/500000)⟩⟩, .regular ⟨.polynomial 6,[8, 145, 150, 148, 96],⟨areaIndex (4,5,8),true,(12783/125000)⟩⟩,
   .regular ⟨.polynomial 9,[156, 34, 149, 18, 10, 159, 124],⟨areaIndex (1,3,7),true,(117721/1000000)⟩⟩, .regular ⟨.polynomial 10,[10, 158, 1, 19, 152, 160, 84],⟨areaIndex (1,5,7),true,(27127/125000)⟩⟩,
   .regular ⟨.polynomial 35,[176, 154, 54, 24, 175, 11, 99],⟨areaIndex (0,4,7),true,(15893/125000)⟩⟩, .regular ⟨.polynomial 12,[177, 154, 151, 25, 172, 13, 127],⟨areaIndex (0,3,8),true,(154199/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[1, 155, 25, 26, 173, 156, 128],⟨areaIndex (0,7,8),true,(4851/50000)⟩⟩, .regular ⟨.polynomial 14,[165, 155, 5, 23, 10, 157, 31],⟨areaIndex (2,4,7),true,(110541/500000)⟩⟩,
   .regular ⟨.polynomial 36,[18, 3, 165],⟨areaIndex (0,1,4),true,(338739/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 9, 153],⟨areaIndex (0,3,5),true,(81457/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(81457/200000)⟩, ⟨areaIndex (0,1,4),true,(338739/1000000)⟩, ⟨areaIndex (2,4,7),true,(110541/500000)⟩,
   ⟨areaIndex (0,7,8),true,(4851/50000)⟩, ⟨areaIndex (0,3,8),true,(154199/1000000)⟩, ⟨areaIndex (0,4,7),true,(15893/125000)⟩,
   ⟨areaIndex (1,5,7),true,(27127/125000)⟩, ⟨areaIndex (1,3,7),true,(117721/1000000)⟩, ⟨areaIndex (4,5,8),true,(12783/125000)⟩,
   ⟨areaIndex (1,5,8),true,(120319/500000)⟩, ⟨areaIndex (0,5,8),true,(80043/500000)⟩, ⟨areaIndex (1,2,5),true,(18111/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 18,[177, 10, 8],⟨areaIndex (0,4,5),true,(7107/20000)⟩⟩, .regular ⟨.polynomial 20,[135, 14, 9],⟨areaIndex (1,5,8),false,(474807/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 31, 152],⟨areaIndex (4,5,7),true,(31377/100000)⟩⟩, .support 23 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [17, 24] ⟨areaIndex (1,2,4),true,(168759/1000000)⟩,
   .support 24 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [18, 26] ⟨areaIndex (1,2,3),true,(33769/250000)⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (0,2,5),true,(7107/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[154, 13, 187, 26, 183, 19, 162],⟨areaIndex (4,7,8),true,(59273/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[153, 9, 12, 26, 22, 169, 162],⟨areaIndex (3,7,9),true,(773/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[150, 16, 18, 185, 189, 68, 20],⟨areaIndex (3,7,8),true,(24181/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[104, 158, 184, 12, 198, 23, 180],⟨areaIndex (1,2,7),true,(119251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[144, 18, 19, 23, 199, 156, 155],⟨areaIndex (0,2,8),false,(366013/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[145, 19, 20, 24, 6, 175, 29],⟨areaIndex (2,3,8),true,(328347/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(328347/1000000)⟩, ⟨areaIndex (0,2,8),false,(366013/500000)⟩, ⟨areaIndex (1,2,7),true,(119251/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(24181/200000)⟩, ⟨areaIndex (3,7,9),true,(773/5000)⟩, ⟨areaIndex (4,7,8),true,(59273/500000)⟩,
   ⟨areaIndex (0,2,5),true,(7107/20000)⟩, ⟨areaIndex (1,2,3),true,(33769/250000)⟩, ⟨areaIndex (1,2,4),true,(168759/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(31377/100000)⟩, ⟨areaIndex (1,5,8),false,(474807/1000000)⟩, ⟨areaIndex (0,4,5),true,(7107/20000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[117, 166, 171, 0, 6, 12],⟨areaIndex (0,5,8),true,(4043/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[118, 167, 172, 1, 8, 148],⟨areaIndex (1,3,8),false,(570209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[119, 168, 173, 2, 10, 184, 148],⟨areaIndex (1,4,8),false,(457303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[147, 12, 175, 17, 204, 16, 203],⟨areaIndex (0,1,7),true,(118923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[148, 13, 176, 18, 202, 10],⟨areaIndex (0,2,7),true,(146071/1000000)⟩⟩, .regular ⟨.polynomial 27,[175, 8],⟨areaIndex (2,3,5),true,(144151/200000)⟩⟩,
   .regular ⟨.polynomial 0,[176, 11],⟨areaIndex (2,4,5),true,(179599/250000)⟩⟩, .regular ⟨.polynomial 28,[23, 6, 173],⟨areaIndex (0,3,5),true,(408919/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[201, 195, 12],⟨areaIndex (0,3,9),true,(1703/5000)⟩⟩, .regular ⟨.polynomial 30,[11, 186, 179],⟨areaIndex (1,2,8),true,(305251/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[189, 187, 15],⟨areaIndex (1,4,8),true,(152273/500000)⟩⟩, .regular ⟨.polynomial 32,[177, 14, 173],⟨areaIndex (3,5,7),true,(61381/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(61381/200000)⟩, ⟨areaIndex (1,4,8),true,(152273/500000)⟩, ⟨areaIndex (1,2,8),true,(305251/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(1703/5000)⟩, ⟨areaIndex (0,3,5),true,(408919/1000000)⟩, ⟨areaIndex (2,4,5),true,(179599/250000)⟩,
   ⟨areaIndex (2,3,5),true,(144151/200000)⟩, ⟨areaIndex (0,2,7),true,(146071/1000000)⟩, ⟨areaIndex (0,1,7),true,(118923/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(457303/1000000)⟩, ⟨areaIndex (1,3,8),false,(570209/1000000)⟩, ⟨areaIndex (0,5,8),true,(4043/25000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 38,[213, 183, 18, 2, 13],⟨areaIndex (1,2,5),true,(22953/125000)⟩⟩, .regular ⟨.polynomial 33,[19, 179, 5, 184, 130],⟨areaIndex (0,5,8),true,(81111/500000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 34, 194, 185, 158],⟨areaIndex (1,5,8),true,(30117/125000)⟩⟩, .regular ⟨.polynomial 6,[8, 181, 186, 184, 132],⟨areaIndex (4,5,8),true,(25567/250000)⟩⟩,
   .regular ⟨.polynomial 9,[192, 34, 185, 18, 10, 195, 160],⟨areaIndex (1,3,7),true,(58883/500000)⟩⟩, .regular ⟨.polynomial 35,[211, 189, 89, 23, 210, 10, 134],⟨areaIndex (0,4,7),true,(31957/250000)⟩⟩,
   .regular ⟨.polynomial 12,[212, 189, 186, 24, 207, 12, 162],⟨areaIndex (0,3,8),true,(77421/500000)⟩⟩, .regular ⟨.polynomial 37,[1, 190, 24, 25, 208, 191, 163],⟨areaIndex (0,7,8),true,(98049/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[200, 190, 4, 22, 9, 192, 30],⟨areaIndex (2,4,7),true,(221269/1000000)⟩⟩, .regular ⟨.polynomial 36,[17, 3, 200],⟨areaIndex (0,1,4),true,(339751/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 8, 188],⟨areaIndex (0,3,5),true,(25629/62500)⟩⟩, .regular ⟨.polynomial 18,[212, 9, 7],⟨areaIndex (0,4,5),true,(35749/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(35749/100000)⟩, ⟨areaIndex (0,3,5),true,(25629/62500)⟩, ⟨areaIndex (0,1,4),true,(339751/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(221269/1000000)⟩, ⟨areaIndex (0,7,8),true,(98049/1000000)⟩, ⟨areaIndex (0,3,8),true,(77421/500000)⟩,
   ⟨areaIndex (0,4,7),true,(31957/250000)⟩, ⟨areaIndex (1,3,7),true,(58883/500000)⟩, ⟨areaIndex (4,5,8),true,(25567/250000)⟩,
   ⟨areaIndex (1,5,8),true,(30117/125000)⟩, ⟨areaIndex (0,5,8),true,(81111/500000)⟩, ⟨areaIndex (1,2,5),true,(22953/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 20,[170, 13, 8],⟨areaIndex (1,5,8),false,(474763/1000000)⟩⟩, .regular ⟨.polynomial 22,[9, 30, 187],⟨areaIndex (4,5,7),true,(156907/500000)⟩⟩,
   .support 23 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [16, 23] ⟨areaIndex (1,2,4),true,(168797/1000000)⟩, .support 24 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [17, 25] ⟨areaIndex (1,2,3),true,(135107/1000000)⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (0,2,5),true,(35749/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[189, 12, 222, 25, 218, 18, 197],⟨areaIndex (4,7,8),true,(118551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[188, 9, 12, 25, 21, 204, 197],⟨areaIndex (3,7,9),true,(31029/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[185, 15, 17, 220, 224, 103, 19],⟨areaIndex (3,7,8),true,(30239/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[139, 193, 219, 12, 233, 22, 215],⟨areaIndex (1,2,7),true,(119257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[179, 17, 18, 22, 234, 191, 190],⟨areaIndex (0,2,8),false,(732017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[180, 18, 19, 23, 6, 210, 28],⟨areaIndex (2,3,8),true,(328437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[152, 201, 206, 0, 6, 12],⟨areaIndex (0,5,8),true,(81397/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(81397/500000)⟩, ⟨areaIndex (2,3,8),true,(328437/1000000)⟩, ⟨areaIndex (0,2,8),false,(732017/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(119257/1000000)⟩, ⟨areaIndex (3,7,8),true,(30239/250000)⟩, ⟨areaIndex (3,7,9),true,(31029/200000)⟩,
   ⟨areaIndex (4,7,8),true,(118551/1000000)⟩, ⟨areaIndex (0,2,5),true,(35749/100000)⟩, ⟨areaIndex (1,2,3),true,(135107/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(168797/1000000)⟩, ⟨areaIndex (4,5,7),true,(156907/500000)⟩, ⟨areaIndex (1,5,8),false,(474763/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[153, 202, 207, 1, 8, 183],⟨areaIndex (1,3,8),false,(285103/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[154, 203, 208, 2, 10, 219, 183],⟨areaIndex (1,4,8),false,(457299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[182, 12, 210, 17, 239, 16, 238],⟨areaIndex (0,1,7),true,(11903/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[183, 13, 211, 18, 237, 10],⟨areaIndex (0,2,7),true,(146683/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[210, 8],⟨areaIndex (2,3,5),true,(360403/500000)⟩⟩, .regular ⟨.polynomial 0,[211, 11],⟨areaIndex (2,4,5),true,(718401/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[23, 6, 208],⟨areaIndex (0,3,5),true,(102659/250000)⟩⟩, .regular ⟨.polynomial 29,[236, 230, 12],⟨areaIndex (0,3,9),true,(68229/200000)⟩⟩,
   .regular ⟨.polynomial 30,[11, 221, 214],⟨areaIndex (1,2,8),true,(305257/1000000)⟩⟩, .regular ⟨.polynomial 31,[224, 222, 15],⟨areaIndex (1,4,8),true,(304551/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[212, 14, 208],⟨areaIndex (3,5,7),true,(76739/250000)⟩⟩, .regular ⟨.polynomial 38,[248, 218, 18, 2, 13],⟨areaIndex (1,2,5),true,(92261/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(92261/500000)⟩, ⟨areaIndex (3,5,7),true,(76739/250000)⟩, ⟨areaIndex (1,4,8),true,(304551/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(305257/1000000)⟩, ⟨areaIndex (0,3,9),true,(68229/200000)⟩, ⟨areaIndex (0,3,5),true,(102659/250000)⟩,
   ⟨areaIndex (2,4,5),true,(718401/1000000)⟩, ⟨areaIndex (2,3,5),true,(360403/500000)⟩, ⟨areaIndex (0,2,7),true,(146683/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(11903/100000)⟩, ⟨areaIndex (1,4,8),false,(457299/1000000)⟩, ⟨areaIndex (1,3,8),false,(285103/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 33,[19, 214, 5, 219, 165],⟨areaIndex (0,5,8),true,(16297/100000)⟩⟩, .regular ⟨.polynomial 5,[1, 33, 229, 220, 193],⟨areaIndex (1,5,8),true,(241041/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 216, 221, 219, 167],⟨areaIndex (4,5,8),true,(102269/1000000)⟩⟩, .regular ⟨.polynomial 10,[9, 228, 0, 18, 222, 230, 154],⟨areaIndex (1,5,7),true,(108519/500000)⟩⟩,
   .regular ⟨.polynomial 35,[246, 224, 124, 23, 245, 10, 169],⟨areaIndex (0,4,7),true,(64037/500000)⟩⟩, .regular ⟨.polynomial 12,[247, 224, 221, 24, 242, 12, 197],⟨areaIndex (0,3,8),true,(155073/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[1, 225, 24, 25, 243, 226, 198],⟨areaIndex (0,7,8),true,(98417/1000000)⟩⟩, .regular ⟨.polynomial 14,[235, 225, 4, 22, 9, 227, 30],⟨areaIndex (2,4,7),true,(55323/250000)⟩⟩,
   .regular ⟨.polynomial 36,[17, 3, 235],⟨areaIndex (0,1,4),true,(42513/125000)⟩⟩, .regular ⟨.polynomial 17,[3, 8, 223],⟨areaIndex (0,3,5),true,(411043/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[247, 9, 7],⟨areaIndex (0,4,5),true,(358239/1000000)⟩⟩, .regular ⟨.polynomial 20,[205, 13, 8],⟨areaIndex (1,5,8),false,(474757/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(474757/1000000)⟩, ⟨areaIndex (0,4,5),true,(358239/1000000)⟩, ⟨areaIndex (0,3,5),true,(411043/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(42513/125000)⟩, ⟨areaIndex (2,4,7),true,(55323/250000)⟩, ⟨areaIndex (0,7,8),true,(98417/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(155073/1000000)⟩, ⟨areaIndex (0,4,7),true,(64037/500000)⟩, ⟨areaIndex (1,5,7),true,(108519/500000)⟩,
   ⟨areaIndex (4,5,8),true,(102269/1000000)⟩, ⟨areaIndex (1,5,8),true,(241041/1000000)⟩, ⟨areaIndex (0,5,8),true,(16297/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 22,[9, 30, 222],⟨areaIndex (4,5,7),true,(15691/50000)⟩⟩, .support 23 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [16, 23] ⟨areaIndex (1,2,4),true,(168801/1000000)⟩,
   .support 24 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [17, 25] ⟨areaIndex (1,2,3),true,(13511/100000)⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (0,2,5),true,(358239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[222, 8, 11, 24, 20, 238, 231],⟨areaIndex (3,7,9),true,(19411/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[219, 14, 16, 254, 258, 137, 18],⟨areaIndex (3,7,8),true,(120973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[173, 227, 253, 11, 267, 21, 249],⟨areaIndex (1,2,7),true,(59629/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[213, 16, 17, 21, 268, 225, 224],⟨areaIndex (0,2,8),false,(146403/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[214, 17, 18, 22, 5, 244, 27],⟨areaIndex (2,3,8),true,(328459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,4, false⟩,[215, 18, 19, 23, 7, 27],⟨areaIndex (2,4,8),true,(133881/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[187, 236, 241, 1, 6, 12],⟨areaIndex (0,5,8),true,(40793/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[188, 237, 242, 2, 8, 218],⟨areaIndex (1,3,8),false,(114041/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(114041/200000)⟩, ⟨areaIndex (0,5,8),true,(40793/250000)⟩, ⟨areaIndex (2,4,8),true,(133881/500000)⟩,
   ⟨areaIndex (2,3,8),true,(328459/1000000)⟩, ⟨areaIndex (0,2,8),false,(146403/200000)⟩, ⟨areaIndex (1,2,7),true,(59629/500000)⟩,
   ⟨areaIndex (3,7,8),true,(120973/1000000)⟩, ⟨areaIndex (3,7,9),true,(19411/125000)⟩, ⟨areaIndex (0,2,5),true,(358239/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(13511/100000)⟩, ⟨areaIndex (1,2,4),true,(168801/1000000)⟩, ⟨areaIndex (4,5,7),true,(15691/50000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[216, 11, 244, 16, 273, 15, 272],⟨areaIndex (0,1,7),true,(119067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[217, 12, 245, 17, 271, 9],⟨areaIndex (0,2,7),true,(146881/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[244, 8],⟨areaIndex (2,3,5),true,(720823/1000000)⟩⟩, .regular ⟨.polynomial 28,[21, 4, 241],⟨areaIndex (0,3,5),true,(82249/200000)⟩⟩,
   .regular ⟨.polynomial 29,[269, 263, 11],⟨areaIndex (0,3,9),true,(42661/125000)⟩⟩, .regular ⟨.polynomial 30,[10, 254, 247],⟨areaIndex (1,2,8),true,(152629/500000)⟩⟩,
   .regular ⟨.polynomial 32,[244, 12, 240],⟨areaIndex (3,5,7),true,(306973/1000000)⟩⟩, .regular ⟨.polynomial 38,[280, 250, 15, 1, 11],⟨areaIndex (1,2,5),true,(36967/200000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 246, 4, 251, 197],⟨areaIndex (0,5,8),true,(81617/500000)⟩⟩, .regular ⟨.polynomial 5,[1, 30, 261, 252, 225],⟨areaIndex (1,5,8),true,(120539/500000)⟩⟩,
   .regular ⟨.polynomial 35,[276, 254, 154, 18, 275, 40, 199],⟨areaIndex (0,4,7),true,(801/6250)⟩⟩, .regular ⟨.polynomial 12,[277, 254, 251, 19, 272, 8, 227],⟨areaIndex (0,3,8),true,(77577/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(77577/500000)⟩, ⟨areaIndex (0,4,7),true,(801/6250)⟩, ⟨areaIndex (1,5,8),true,(120539/500000)⟩,
   ⟨areaIndex (0,5,8),true,(81617/500000)⟩, ⟨areaIndex (1,2,5),true,(36967/200000)⟩, ⟨areaIndex (3,5,7),true,(306973/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(152629/500000)⟩, ⟨areaIndex (0,3,9),true,(42661/125000)⟩, ⟨areaIndex (0,3,5),true,(82249/200000)⟩,
   ⟨areaIndex (2,3,5),true,(720823/1000000)⟩, ⟨areaIndex (0,2,7),true,(146881/1000000)⟩, ⟨areaIndex (0,1,7),true,(119067/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 14,[264, 254, 33, 17, 38, 256, 24],⟨areaIndex (2,4,7),true,(44259/200000)⟩⟩, .regular ⟨.polynomial 36,[12, 2, 264],⟨areaIndex (0,1,4),true,(340227/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 5, 252],⟨areaIndex (0,3,5),true,(102847/250000)⟩⟩, .regular ⟨.polynomial 18,[276, 6, 36],⟨areaIndex (0,4,5),true,(358503/1000000)⟩⟩,
   .support 24 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [10, 16] ⟨areaIndex (1,2,3),true,(135111/1000000)⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (0,2,5),true,(358503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[248, 5, 7, 16, 13, 264, 257],⟨areaIndex (3,7,9),true,(6213/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[245, 40, 10, 280, 284, 163, 12],⟨areaIndex (3,7,8),true,(60489/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[238, 41, 10, 46, 3, 268, 17],⟨areaIndex (2,3,8),true,(20529/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[210, 259, 264, 0, 3, 6],⟨areaIndex (0,5,8),true,(32661/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[238, 33, 266, 9, 295, 8, 294],⟨areaIndex (0,1,7),true,(2977/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[239, 34, 267, 10, 293, 5],⟨areaIndex (0,2,7),true,(36737/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(36737/250000)⟩, ⟨areaIndex (0,1,7),true,(2977/25000)⟩, ⟨areaIndex (0,5,8),true,(32661/200000)⟩,
   ⟨areaIndex (2,3,8),true,(20529/62500)⟩, ⟨areaIndex (3,7,8),true,(60489/500000)⟩, ⟨areaIndex (3,7,9),true,(6213/40000)⟩,
   ⟨areaIndex (0,2,5),true,(358503/1000000)⟩, ⟨areaIndex (1,2,3),true,(135111/1000000)⟩, ⟨areaIndex (0,4,5),true,(358503/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(102847/250000)⟩, ⟨areaIndex (0,1,4),true,(340227/1000000)⟩, ⟨areaIndex (2,4,7),true,(44259/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 27,[266, 4],⟨areaIndex (2,3,5),true,(180207/250000)⟩⟩, .regular ⟨.polynomial 28,[13, 3, 263],⟨areaIndex (0,3,5),true,(411459/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[291, 285, 7],⟨areaIndex (0,3,9),true,(13653/40000)⟩⟩, .regular ⟨.polynomial 32,[265, 7, 261],⟨areaIndex (3,5,7),true,(153489/500000)⟩⟩,
   .regular ⟨.polynomial 38,[301, 271, 10, 22, 32],⟨areaIndex (1,2,5),true,(36989/200000)⟩⟩, .regular ⟨.polynomial 33,[11, 267, 3, 272, 218],⟨areaIndex (0,5,8),true,(163327/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 51, 282, 273, 246],⟨areaIndex (1,5,8),true,(24109/100000)⟩⟩, .regular ⟨.polynomial 35,[297, 275, 175, 13, 296, 61, 220],⟨areaIndex (0,4,7),true,(12819/100000)⟩⟩,
   .regular ⟨.polynomial 12,[298, 275, 272, 14, 293, 7, 248],⟨areaIndex (0,3,8),true,(77591/500000)⟩⟩, .regular ⟨.polynomial 36,[10, 1, 284],⟨areaIndex (0,1,4),true,(34027/100000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 4, 272],⟨areaIndex (0,3,5),true,(411509/1000000)⟩⟩, .regular ⟨.polynomial 18,[296, 5, 56],⟨areaIndex (0,4,5),true,(89649/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(89649/250000)⟩, ⟨areaIndex (0,3,5),true,(411509/1000000)⟩, ⟨areaIndex (0,1,4),true,(34027/100000)⟩,
   ⟨areaIndex (0,3,8),true,(77591/500000)⟩, ⟨areaIndex (0,4,7),true,(12819/100000)⟩, ⟨areaIndex (1,5,8),true,(24109/100000)⟩,
   ⟨areaIndex (0,5,8),true,(163327/1000000)⟩, ⟨areaIndex (1,2,5),true,(36989/200000)⟩, ⟨areaIndex (3,5,7),true,(153489/500000)⟩,
   ⟨areaIndex (0,3,9),true,(13653/40000)⟩, ⟨areaIndex (0,3,5),true,(411459/1000000)⟩, ⟨areaIndex (2,3,5),true,(180207/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 25,[0],⟨areaIndex (0,2,5),true,(89649/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[267, 24, 5, 13, 10, 283, 276],⟨areaIndex (3,7,9),true,(77667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[264, 59, 8, 299, 303, 182, 10],⟨areaIndex (3,7,8),true,(6049/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[257, 60, 8, 65, 22, 287, 14],⟨areaIndex (2,3,8),true,(164233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[229, 278, 283, 0, 3, 5],⟨areaIndex (0,5,8),true,(20419/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[257, 52, 285, 28, 314, 7, 313],⟨areaIndex (0,1,7),true,(23817/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[258, 53, 286, 29, 312, 5],⟨areaIndex (0,2,7),true,(146971/1000000)⟩⟩, .regular ⟨.polynomial 27,[285, 4],⟨areaIndex (2,3,5),true,(72083/100000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 3, 282],⟨areaIndex (0,3,5),true,(205767/500000)⟩⟩, .regular ⟨.polynomial 29,[310, 304, 7],⟨areaIndex (0,3,9),true,(170667/500000)⟩⟩,
   .regular ⟨.polynomial 32,[284, 7, 280],⟨areaIndex (3,5,7),true,(15349/50000)⟩⟩, .regular ⟨.polynomial 38,[320, 290, 10, 41, 51],⟨areaIndex (1,2,5),true,(23123/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(23123/125000)⟩, ⟨areaIndex (3,5,7),true,(15349/50000)⟩, ⟨areaIndex (0,3,9),true,(170667/500000)⟩,
   ⟨areaIndex (0,3,5),true,(205767/500000)⟩, ⟨areaIndex (2,3,5),true,(72083/100000)⟩, ⟨areaIndex (0,2,7),true,(146971/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(23817/200000)⟩, ⟨areaIndex (0,5,8),true,(20419/125000)⟩, ⟨areaIndex (2,3,8),true,(164233/500000)⟩,
   ⟨areaIndex (3,7,8),true,(6049/50000)⟩, ⟨areaIndex (3,7,9),true,(77667/500000)⟩, ⟨areaIndex (0,2,5),true,(89649/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 33,[11, 286, 3, 291, 237],⟨areaIndex (0,5,8),true,(163359/1000000)⟩⟩, .regular ⟨.polynomial 5,[1, 70, 301, 292, 265],⟨areaIndex (1,5,8),true,(48219/200000)⟩⟩,
   .regular ⟨.polynomial 9,[298, 70, 291, 55, 6, 301, 266],⟨areaIndex (1,3,7),true,(58889/500000)⟩⟩, .regular ⟨.polynomial 35,[317, 295, 195, 14, 316, 81, 240],⟨areaIndex (0,4,7),true,(128201/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[318, 295, 292, 15, 313, 8, 268],⟨areaIndex (0,3,8),true,(19399/125000)⟩⟩, .regular ⟨.polynomial 36,[11, 1, 304],⟨areaIndex (0,1,4),true,(170143/500000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 5, 292],⟨areaIndex (0,3,5),true,(411551/1000000)⟩⟩, .regular ⟨.polynomial 18,[316, 6, 76],⟨areaIndex (0,4,5),true,(89657/250000)⟩⟩,
   .regular ⟨.polynomial 25,[0],⟨areaIndex (0,2,5),true,(89657/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[287, 44, 5, 14, 11, 303, 296],⟨areaIndex (3,7,9),true,(155337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[284, 79, 9, 319, 323, 202, 11],⟨areaIndex (3,7,8),true,(120981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[277, 80, 9, 85, 42, 307, 15],⟨areaIndex (2,3,8),true,(328467/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(328467/1000000)⟩, ⟨areaIndex (3,7,8),true,(120981/1000000)⟩, ⟨areaIndex (3,7,9),true,(155337/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(89657/250000)⟩, ⟨areaIndex (0,4,5),true,(89657/250000)⟩, ⟨areaIndex (0,3,5),true,(411551/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(170143/500000)⟩, ⟨areaIndex (0,3,8),true,(19399/125000)⟩, ⟨areaIndex (0,4,7),true,(128201/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(58889/500000)⟩, ⟨areaIndex (1,5,8),true,(48219/200000)⟩, ⟨areaIndex (0,5,8),true,(163359/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[249, 298, 303, 0, 3, 5],⟨areaIndex (0,5,8),true,(20421/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[277, 72, 305, 48, 334, 7, 333],⟨areaIndex (0,1,7),true,(59543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[278, 73, 306, 49, 332, 5],⟨areaIndex (0,2,7),true,(7349/50000)⟩⟩, .regular ⟨.polynomial 27,[305, 4],⟨areaIndex (2,3,5),true,(720831/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 3, 302],⟨areaIndex (0,3,5),true,(10289/25000)⟩⟩, .regular ⟨.polynomial 29,[330, 324, 7],⟨areaIndex (0,3,9),true,(341337/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 315, 7],⟨areaIndex (1,3,8),true,(331759/1000000)⟩⟩, .regular ⟨.polynomial 33,[10, 305, 2, 310, 256],⟨areaIndex (0,5,8),true,(163371/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[334, 312, 212, 11, 333, 98, 257],⟨areaIndex (0,4,7),true,(25641/200000)⟩⟩, .regular ⟨.polynomial 12,[335, 312, 309, 12, 330, 5, 285],⟨areaIndex (0,3,8),true,(38799/250000)⟩⟩,
   .regular ⟨.polynomial 37,[1, 313, 112, 13, 331, 314, 286],⟨areaIndex (0,7,8),true,(98611/1000000)⟩⟩, .regular ⟨.polynomial 13,[324, 313, 309, 76, 4, 315, 83],⟨areaIndex (2,3,7),true,(224297/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(224297/1000000)⟩, ⟨areaIndex (0,7,8),true,(98611/1000000)⟩, ⟨areaIndex (0,3,8),true,(38799/250000)⟩,
   ⟨areaIndex (0,4,7),true,(25641/200000)⟩, ⟨areaIndex (0,5,8),true,(163371/1000000)⟩, ⟨areaIndex (1,3,8),true,(331759/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(341337/1000000)⟩, ⟨areaIndex (0,3,5),true,(10289/25000)⟩, ⟨areaIndex (2,3,5),true,(720831/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(7349/50000)⟩, ⟨areaIndex (0,1,7),true,(59543/500000)⟩, ⟨areaIndex (0,5,8),true,(20421/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 36,[10, 3, 323],⟨areaIndex (0,1,4),true,(340291/1000000)⟩⟩, .regular ⟨.polynomial 40,[10, 2, 315],⟨areaIndex (0,2,8),true,(338591/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 6, 312],⟨areaIndex (0,3,5),true,(411567/1000000)⟩⟩, .regular ⟨.polynomial 18,[336, 7, 96],⟨areaIndex (0,4,5),true,(4483/12500)⟩⟩,
   .regular ⟨.polynomial 25,[0],⟨areaIndex (0,2,5),true,(4483/12500)⟩⟩, .regular ⟨.polynomial 26,[13],⟨areaIndex (3,4,5),false,(279169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[267, 316, 321, 18, 1, 3],⟨areaIndex (0,5,8),true,(81687/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[295, 100, 322, 81, 352, 6, 351],⟨areaIndex (0,1,8),true,(85631/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(85631/500000)⟩, ⟨areaIndex (0,5,8),true,(81687/500000)⟩, ⟨areaIndex (3,4,5),false,(279169/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(4483/12500)⟩, ⟨areaIndex (0,4,5),true,(4483/12500)⟩, ⟨areaIndex (0,3,5),true,(411567/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(338591/1000000)⟩, ⟨areaIndex (0,1,4),true,(340291/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(85631/500000)⟩, ⟨areaIndex (0,2,8),true,(338591/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(411567/1000000)⟩, ⟨areaIndex (0,3,9),true,(341337/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(81687/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,7),true,(59629/500000)⟩, ⟨areaIndex (1,2,8),true,(152629/500000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(304551/1000000)⟩, ⟨areaIndex (1,5,7),true,(108519/500000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(720831/1000000)⟩, ⟨areaIndex (2,3,7),true,(224297/1000000)⟩, ⟨areaIndex (2,4,7),true,(44259/200000)⟩,
   ⟨areaIndex (2,4,8),true,(133881/500000)⟩, ⟨areaIndex (2,4,8),false,(483577/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(279169/1000000)⟩, ⟨areaIndex (4,5,7),true,(15691/50000)⟩, ⟨areaIndex (4,5,8),true,(102269/1000000)⟩]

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
  have hsub : exported.all (state24.contains) = true := by decide +kernel
  intro e he
  exact hb25 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppmpStage0
