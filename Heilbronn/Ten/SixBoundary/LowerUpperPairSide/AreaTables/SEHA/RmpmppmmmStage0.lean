module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmppmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmppmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(608703/1000000)), ((21139/200000),(553651/1000000)), ((514613/1000000),(881577/1000000)), ((491079/1000000),(907/1000)), ((514613/1000000),(881577/1000000)), ((12779/25000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((35059/100000),(788577/1000000)), ((303163/1000000),(375467/500000)), ((6963/50000),(577247/1000000)), ((324983/1000000),(773197/1000000)), ((71/100),(1)), ((119863/1000000),(240783/500000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true,
   Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true, Bracket.fact (1,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(548341814369/1000000000000)⟩, ⟨areaIndex (4,5,9),false,(833798435369/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(952140991/1000000000)⟩, ⟨areaIndex (1,5,7),false,(76225196913/100000000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,7),false,(694055795049/1000000000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(376630269989/500000000000)⟩,
   ⟨areaIndex (0,1,3),false,(773855432347/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(146281624653/1000000000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (548341814369/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (833798435369/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (952140991/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (76225196913/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (694055795049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (376630269989/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (773855432347/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (146281624653/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,2,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,4,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (0,4,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (4,5,9) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,0,5,7,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨8,0,4,5,7⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 0 4 2 5 8 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 0 8 2 4 5 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 0 8 4 5 7 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 1 2 4 5 7 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 4 0 5 7 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 3 9 2 4 5 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 5 8 0 2 4 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 5 8 0 2 4 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 5 8 0 4 7 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 5 9 0 2 4 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 5 9 2 3 4 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 7 8 0 2 4 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 7 8 3 4 5 9

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (0,3,4,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,3,5,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,4,7,8)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (0,5,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (1,2,4,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,5,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (2,4,5,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,4,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (2,5,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (3,7,8,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (4,5,7,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (4,7,8,9)

def clause46 : Clause := [(relation46.index facts true).getD []]

def terms47 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms50 : SignedPoly := [((1),[(0,5,7),(5,7,9)]), ((1023/1000),[(0,5,7)]), ((-1023/1000),[(0,5,9)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 9) (e := 7) (sg := true) (by decide) (by decide +kernel)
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

def terms52 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation53 : Relation := .fan (0,3,4) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (1,2,4) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (2,5,7) 8

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (3,5,9) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (3,8,9) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (4,8,9) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨3,5,7,8,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨4,0,3,5,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨7,3,5,8,9⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨8,0,3,4,7⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 0 8 2 4 7 9

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 2 7 0 3 4 8

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 4 7 2 3 5 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 7 9 0 3 4 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (0,4,7,9)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (0,5,7,9)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (5,7,8,9)

def clause72 : Clause := [(relation72.index facts true).getD []]

def terms73 : SignedPoly := [((-1),[(0,3,4),(0,4,7)]), ((-2697/5000),[(0,3,4)]), ((2697/5000),[(3,4,7)])]

def clause73 : Clause := [(terms73.index facts).getD []]

theorem clause73_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause73).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms73 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 4) (b := 0) (c := 7) (d := 3) (sg := true) (ps := [8]) (i := 0) (by decide +kernel)
  norm_num [terms73,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   clause47_holds S hbox hs,
   clause48_holds S hbox hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   clause52_holds S hs,
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   clause73_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 19],⟨areaIndex (4,7,8),false,(233949/1000000)⟩⟩, .regular ⟨.polynomial 1,[14, 51, 34],⟨areaIndex (0,2,7),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[13, 52, 23],⟨areaIndex (0,7,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 3,[14, 52, 23],⟨areaIndex (0,8,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 25, 22],⟨areaIndex (4,5,7),false,(461799/1000000)⟩⟩, .regular ⟨.polynomial 5,[62, 56, 61, 60, 19],⟨areaIndex (0,2,5),true,(19433/200000)⟩⟩,
   .regular ⟨.polynomial 6,[63, 40, 0, 51, 19],⟨areaIndex (1,2,5),true,(51981/500000)⟩⟩, .regular ⟨.polynomial 7,[64, 39, 62, 51, 15],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 43, 52, 44, 17],⟨areaIndex (2,5,9),true,(106931/1000000)⟩⟩, .regular ⟨.polynomial 9,[63, 51, 62, 52, 24],⟨areaIndex (3,5,7),true,(29233/250000)⟩⟩,
   .regular ⟨.polynomial 10,[60, 42, 58, 43, 23],⟨areaIndex (4,7,9),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 11,[62, 0, 61, 34, 22],⟨areaIndex (4,5,7),true,(230841/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(230841/1000000)⟩, ⟨areaIndex (4,7,9),true,(25661/250000)⟩, ⟨areaIndex (3,5,7),true,(29233/250000)⟩,
   ⟨areaIndex (2,5,9),true,(106931/1000000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (1,2,5),true,(51981/500000)⟩,
   ⟨areaIndex (0,2,5),true,(19433/200000)⟩, ⟨areaIndex (4,5,7),false,(461799/1000000)⟩, ⟨areaIndex (0,8,9),false,(508137/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(508137/1000000)⟩, ⟨areaIndex (0,2,7),false,(509577/1000000)⟩, ⟨areaIndex (4,7,8),false,(233949/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[68, 38, 66, 51, 19],⟨areaIndex (0,5,9),true,(133/1250)⟩⟩, .regular ⟨.polynomial 13,[6, 39, 56, 4, 17],⟨areaIndex (1,5,9),true,(38429/250000)⟩⟩,
   .regular ⟨.polynomial 14,[57, 33, 54, 4, 19],⟨areaIndex (3,5,8),true,(98939/1000000)⟩⟩, .regular ⟨.polynomial 15,[58, 32, 1, 0, 17],⟨areaIndex (1,5,8),true,(2449/25000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 33, 42, 35, 16],⟨areaIndex (3,5,8),true,(27507/200000)⟩⟩, .regular ⟨.polynomial 17,[5, 34, 40, 36, 17],⟨areaIndex (4,5,8),true,(31371/200000)⟩⟩,
   .regular ⟨.polynomial 18,[70, 38, 67, 42, 14],⟨areaIndex (3,4,8),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 19,[68, 38, 65, 1, 18],⟨areaIndex (0,5,8),true,(49661/500000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 47, 68, 55, 32],⟨areaIndex (2,4,9),true,(93141/1000000)⟩⟩, .regular ⟨.polynomial 21,[65, 47, 7, 56, 27],⟨areaIndex (2,5,9),true,(55997/500000)⟩⟩,
   .regular ⟨.polynomial 22,[39, 77, 52, 73, 0, 71, 33],⟨areaIndex (2,5,8),true,(5937/62500)⟩⟩, .regular ⟨.polynomial 23,[57, 69, 54, 72, 56, 3, 18],⟨areaIndex (0,2,8),true,(4319/20000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(4319/20000)⟩, ⟨areaIndex (2,5,8),true,(5937/62500)⟩, ⟨areaIndex (2,5,9),true,(55997/500000)⟩,
   ⟨areaIndex (2,4,9),true,(93141/1000000)⟩, ⟨areaIndex (0,5,8),true,(49661/500000)⟩, ⟨areaIndex (3,4,8),true,(51063/500000)⟩,
   ⟨areaIndex (4,5,8),true,(31371/200000)⟩, ⟨areaIndex (3,5,8),true,(27507/200000)⟩, ⟨areaIndex (1,5,8),true,(2449/25000)⟩,
   ⟨areaIndex (3,5,8),true,(98939/1000000)⟩, ⟨areaIndex (1,5,9),true,(38429/250000)⟩, ⟨areaIndex (0,5,9),true,(133/1250)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[42, 73, 13, 4, 47, 70, 19],⟨areaIndex (0,8,9),true,(8721/40000)⟩⟩, .regular ⟨.polynomial 25,[13, 69, 43, 70, 14, 18, 26],⟨areaIndex (1,2,7),true,(65951/500000)⟩⟩,
   .regular ⟨.polynomial 26,[73, 5, 44, 81, 13, 59, 29],⟨areaIndex (0,7,9),true,(260337/1000000)⟩⟩, .regular ⟨.polynomial 27,[15, 62, 58, 54, 60, 53, 30],⟨areaIndex (3,7,9),true,(31749/250000)⟩⟩,
   .regular ⟨.polynomial 28,[83, 47, 61, 8, 78, 5, 26],⟨areaIndex (4,5,8),true,(98397/500000)⟩⟩, .regular ⟨.polynomial 29,[84, 46, 8, 9, 21, 0, 40],⟨areaIndex (2,5,8),true,(52467/500000)⟩⟩,
   .regular ⟨.polynomial 30,[80, 47, 19, 10, 78, 49, 27],⟨areaIndex (4,5,8),true,(198143/1000000)⟩⟩, .regular ⟨.polynomial 31,[86, 49, 64, 18, 81, 9, 32],⟨areaIndex (0,2,7),true,(281563/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[69, 50, 60, 10, 65, 58, 33],⟨areaIndex (2,3,7),true,(32381/250000)⟩⟩, .regular ⟨.polynomial 33,[88, 49, 12, 79, 25, 55, 44],⟨areaIndex (2,7,8),true,(93141/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[63, 50, 57, 59, 61, 53, 36],⟨areaIndex (4,7,8),true,(100527/1000000)⟩⟩, .regular ⟨.polynomial 35,[87, 84, 16],⟨areaIndex (0,3,4),true,(144063/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(144063/500000)⟩, ⟨areaIndex (4,7,8),true,(100527/1000000)⟩, ⟨areaIndex (2,7,8),true,(93141/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(32381/250000)⟩, ⟨areaIndex (0,2,7),true,(281563/1000000)⟩, ⟨areaIndex (4,5,8),true,(198143/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(52467/500000)⟩, ⟨areaIndex (4,5,8),true,(98397/500000)⟩, ⟨areaIndex (3,7,9),true,(31749/250000)⟩,
   ⟨areaIndex (0,7,9),true,(260337/1000000)⟩, ⟨areaIndex (1,2,7),true,(65951/500000)⟩, ⟨areaIndex (0,8,9),true,(8721/40000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[88, 16, 19],⟨areaIndex (0,3,5),true,(329857/1000000)⟩⟩, .regular ⟨.polynomial 37,[86, 83, 2],⟨areaIndex (0,4,7),true,(286527/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[18, 84, 57],⟨areaIndex (0,5,7),true,(142661/500000)⟩⟩, .regular ⟨.polynomial 39,[13, 80, 72],⟨areaIndex (1,2,4),true,(158951/500000)⟩⟩,
   .regular ⟨.polynomial 40,[24, 78, 59],⟨areaIndex (1,5,7),true,(7099/25000)⟩⟩, .regular ⟨.polynomial 41,[44, 74, 29],⟨areaIndex (2,5,7),false,(69717/125000)⟩⟩,
   .regular ⟨.polynomial 42,[75, 8, 7],⟨areaIndex (2,4,8),true,(71667/250000)⟩⟩, .regular ⟨.polynomial 43,[13, 9, 62],⟨areaIndex (2,5,7),true,(11643/40000)⟩⟩,
   .regular ⟨.polynomial 44,[69, 16, 60],⟨areaIndex (3,8,9),true,(78249/250000)⟩⟩, .regular ⟨.polynomial 45,[33, 46, 34],⟨areaIndex (5,7,9),false,(250157/500000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 35, 62],⟨areaIndex (4,8,9),true,(296171/1000000)⟩⟩, .regular ⟨.polynomial 47,[70],⟨areaIndex (3,4,9),false,(186137/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(186137/1000000)⟩, ⟨areaIndex (4,8,9),true,(296171/1000000)⟩, ⟨areaIndex (5,7,9),false,(250157/500000)⟩,
   ⟨areaIndex (3,8,9),true,(78249/250000)⟩, ⟨areaIndex (2,5,7),true,(11643/40000)⟩, ⟨areaIndex (2,4,8),true,(71667/250000)⟩,
   ⟨areaIndex (2,5,7),false,(69717/125000)⟩, ⟨areaIndex (1,5,7),true,(7099/25000)⟩, ⟨areaIndex (1,2,4),true,(158951/500000)⟩,
   ⟨areaIndex (0,5,7),true,(142661/500000)⟩, ⟨areaIndex (0,4,7),true,(286527/1000000)⟩, ⟨areaIndex (0,3,5),true,(329857/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[75],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 48,[78],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[76],⟨areaIndex (3,4,5),false,(186137/1000000)⟩⟩, .support 49 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [12, 9] ⟨areaIndex (0,2,5),true,(25953/200000)⟩,
   .support 50 ⟨areaIndex (0,5,7), areaIndex (5,7,9), areaIndex (0,5,9), (1023/1000)⟩ [13, 6] ⟨areaIndex (0,5,9),true,(7289/50000)⟩, .regular ⟨.polynomial 51,[82],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,9, true⟩,[67, 87, 16, 22, 46, 65],⟨areaIndex (0,7,9),false,(470571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[68, 88, 17, 23, 3, 58],⟨areaIndex (2,5,7),false,(488361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[69, 89, 18, 24, 104, 35],⟨areaIndex (4,7,9),true,(25871/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,5,9, true⟩,[70, 90, 19, 25, 4, 35, 8],⟨areaIndex (5,7,9),false,(396489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[71, 15, 107, 34, 71],⟨areaIndex (0,2,8),false,(501909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,3,5, false⟩,[70, 2, 32, 21, 22, 8, 85],⟨areaIndex (3,5,7),true,(161059/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(161059/1000000)⟩, ⟨areaIndex (0,2,8),false,(501909/1000000)⟩, ⟨areaIndex (5,7,9),false,(396489/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(25871/250000)⟩, ⟨areaIndex (2,5,7),false,(488361/1000000)⟩, ⟨areaIndex (0,7,9),false,(470571/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,5,9),true,(7289/50000)⟩, ⟨areaIndex (0,2,5),true,(25953/200000)⟩,
   ⟨areaIndex (3,4,5),false,(186137/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,4,5, false⟩,[71, 3, 33, 22, 111, 83],⟨areaIndex (4,5,7),true,(47373/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[72, 14, 36, 110, 72],⟨areaIndex (0,8,9),false,(245483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[72, 81, 108, 42, 26, 91, 90],⟨areaIndex (3,4,8),true,(23829/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[70, 3, 22, 105, 107, 98, 41],⟨areaIndex (2,7,9),true,(94783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[67, 3, 20, 97, 99, 91, 90],⟨areaIndex (3,7,9),true,(156401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[9, 84, 31, 35, 101, 5],⟨areaIndex (3,5,8),true,(166767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[16, 84, 1, 6, 15, 18],⟨areaIndex (3,4,7),false,(120161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[17, 85, 2, 7, 17],⟨areaIndex (3,5,7),false,(43967/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[18, 85, 23, 2, 17, 20],⟨areaIndex (3,4,8),false,(32829/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[19, 86, 24, 3, 19],⟨areaIndex (3,8,9),false,(52737/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[0, 86, 5, 95, 4, 96],⟨areaIndex (3,5,7),true,(85921/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[22, 89, 14, 10, 31, 64, 115],⟨areaIndex (1,2,7),true,(174157/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(174157/1000000)⟩, ⟨areaIndex (3,5,7),true,(85921/500000)⟩, ⟨areaIndex (3,8,9),false,(52737/100000)⟩,
   ⟨areaIndex (3,4,8),false,(32829/200000)⟩, ⟨areaIndex (3,5,7),false,(43967/125000)⟩, ⟨areaIndex (3,4,7),false,(120161/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(166767/1000000)⟩, ⟨areaIndex (3,7,9),true,(156401/1000000)⟩, ⟨areaIndex (2,7,9),true,(94783/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(23829/200000)⟩, ⟨areaIndex (0,8,9),false,(245483/500000)⟩, ⟨areaIndex (4,5,7),true,(47373/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[23, 89, 25, 41, 106, 50],⟨areaIndex (2,5,8),true,(110187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[15, 89, 90, 92, 2, 99],⟨areaIndex (3,5,8),true,(20309/100000)⟩⟩,
   .regular ⟨.polynomial 52,[39, 93],⟨areaIndex (2,4,5),true,(700377/1000000)⟩⟩, .regular ⟨.polynomial 0,[40, 94],⟨areaIndex (4,5,9),true,(700377/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[128, 125, 13],⟨areaIndex (0,3,4),true,(61029/200000)⟩⟩, .regular ⟨.polynomial 54,[5, 118, 110],⟨areaIndex (1,2,4),true,(360157/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[5, 44, 97],⟨areaIndex (2,5,7),true,(37041/125000)⟩⟩, .regular ⟨.polynomial 56,[29, 5, 96],⟨areaIndex (3,8,9),false,(491047/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[105, 15, 96],⟨areaIndex (3,8,9),true,(342401/1000000)⟩⟩, .regular ⟨.polynomial 58,[46, 24, 97],⟨areaIndex (4,8,9),true,(297011/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[139, 7, 30, 4, 95],⟨areaIndex (1,2,5),true,(63449/500000)⟩⟩, .regular ⟨.polynomial 59,[9, 18, 109, 108, 3],⟨areaIndex (3,5,7),true,(98061/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(98061/500000)⟩, ⟨areaIndex (1,2,5),true,(63449/500000)⟩, ⟨areaIndex (4,8,9),true,(297011/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(342401/1000000)⟩, ⟨areaIndex (3,8,9),false,(491047/1000000)⟩, ⟨areaIndex (2,5,7),true,(37041/125000)⟩,
   ⟨areaIndex (1,2,4),true,(360157/1000000)⟩, ⟨areaIndex (0,3,4),true,(61029/200000)⟩, ⟨areaIndex (4,5,9),true,(700377/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(700377/1000000)⟩, ⟨areaIndex (3,5,8),true,(20309/100000)⟩, ⟨areaIndex (2,5,8),true,(110187/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 60,[7, 8, 95, 33, 36],⟨areaIndex (0,4,5),true,(26803/100000)⟩⟩, .regular ⟨.polynomial 11,[0, 28, 47, 9, 96],⟨areaIndex (4,5,7),true,(811/3125)⟩⟩,
   .regular ⟨.polynomial 13,[3, 112, 129, 64, 32],⟨areaIndex (1,5,9),true,(18279/100000)⟩⟩, .regular ⟨.polynomial 16,[3, 104, 113, 106, 29],⟨areaIndex (3,5,8),true,(41757/200000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 105, 12, 107, 30],⟨areaIndex (4,5,8),true,(3518/15625)⟩⟩, .regular ⟨.polynomial 61,[56, 108, 10, 114, 21],⟨areaIndex (2,7,8),true,(28149/250000)⟩⟩,
   .regular ⟨.polynomial 62,[115, 108, 25, 109, 22],⟨areaIndex (7,8,9),true,(115121/1000000)⟩⟩, .regular ⟨.polynomial 63,[143, 2, 140, 3, 22],⟨areaIndex (0,5,8),true,(7683/31250)⟩⟩,
   .regular ⟨.polynomial 64,[144, 57, 141, 117, 23],⟨areaIndex (0,7,8),true,(109647/1000000)⟩⟩, .regular ⟨.polynomial 18,[145, 11, 142, 12, 24],⟨areaIndex (0,8,9),true,(362273/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[138, 120, 7, 129, 100],⟨areaIndex (2,5,9),true,(23167/200000)⟩⟩, .regular ⟨.polynomial 65,[130, 19, 0, 122, 45],⟨areaIndex (2,4,9),true,(19287/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(19287/200000)⟩, ⟨areaIndex (2,5,9),true,(23167/200000)⟩, ⟨areaIndex (0,8,9),true,(362273/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(109647/1000000)⟩, ⟨areaIndex (0,5,8),true,(7683/31250)⟩, ⟨areaIndex (7,8,9),true,(115121/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(28149/250000)⟩, ⟨areaIndex (4,5,8),true,(3518/15625)⟩, ⟨areaIndex (3,5,8),true,(41757/200000)⟩,
   ⟨areaIndex (1,5,9),true,(18279/100000)⟩, ⟨areaIndex (4,5,7),true,(811/3125)⟩, ⟨areaIndex (0,4,5),true,(26803/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 66,[129, 2, 32, 145, 0, 3, 37],⟨areaIndex (4,7,9),true,(26439/250000)⟩⟩, .regular ⟨.polynomial 24,[115, 146, 0, 5, 21, 4, 35],⟨areaIndex (4,5,7),true,(262221/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[21, 8, 147, 65, 150, 131, 29],⟨areaIndex (0,2,7),true,(335391/1000000)⟩⟩, .regular ⟨.polynomial 68,[125, 132, 4, 127, 134, 1, 45],⟨areaIndex (4,7,9),true,(27481/250000)⟩⟩,
   .regular ⟨.polynomial 34,[129, 9, 24, 125, 127, 119, 50],⟨areaIndex (4,7,8),true,(53669/500000)⟩⟩, .regular ⟨.polynomial 69,[24, 10, 150, 36, 153, 1, 46],⟨areaIndex (3,4,8),true,(25457/200000)⟩⟩,
   .regular ⟨.polynomial 69,[25, 11, 151, 37, 154, 2, 33],⟨areaIndex (0,7,9),true,(364901/1000000)⟩⟩, .regular ⟨.polynomial 35,[155, 152, 1],⟨areaIndex (0,3,4),true,(62657/200000)⟩⟩,
   .regular ⟨.polynomial 36,[156, 12, 16],⟨areaIndex (0,3,5),true,(547641/1000000)⟩⟩, .regular ⟨.polynomial 37,[154, 12, 4],⟨areaIndex (0,4,7),true,(61997/200000)⟩⟩,
   .regular ⟨.polynomial 70,[0, 3, 6],⟨areaIndex (0,4,9),true,(78481/100000)⟩⟩, .regular ⟨.polynomial 38,[15, 14, 126],⟨areaIndex (0,5,7),true,(448503/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(448503/1000000)⟩, ⟨areaIndex (0,4,9),true,(78481/100000)⟩, ⟨areaIndex (0,4,7),true,(61997/200000)⟩,
   ⟨areaIndex (0,3,5),true,(547641/1000000)⟩, ⟨areaIndex (0,3,4),true,(62657/200000)⟩, ⟨areaIndex (0,7,9),true,(364901/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(25457/200000)⟩, ⟨areaIndex (4,7,8),true,(53669/500000)⟩, ⟨areaIndex (4,7,9),true,(27481/250000)⟩,
   ⟨areaIndex (0,2,7),true,(335391/1000000)⟩, ⟨areaIndex (4,5,7),true,(262221/1000000)⟩, ⟨areaIndex (4,7,9),true,(26439/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 71,[0, 5, 50],⟨areaIndex (0,5,9),true,(83383/200000)⟩⟩, .regular ⟨.polynomial 72,[128, 126, 18],⟨areaIndex (5,7,9),true,(301121/1000000)⟩⟩,
   .support 73 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (2697/5000)⟩ [6, 43] ⟨areaIndex (0,4,7),true,(10391/31250)⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[124, 144, 0, 12, 4, 15],⟨areaIndex (4,7,9),true,(23833/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,5,9, true⟩,[125, 145, 1, 13, 3, 17, 63],⟨areaIndex (5,7,9),false,(319537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,3,5, false⟩,[124, 1, 10, 2, 8, 62, 139],⟨areaIndex (3,5,7),true,(245723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[64, 4, 49, 0, 64],⟨areaIndex (3,5,7),false,(65923/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,7, false⟩,[2, 24, 132, 134, 0, 50],⟨areaIndex (3,7,8),false,(92229/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(92229/1000000)⟩, ⟨areaIndex (3,5,7),false,(65923/200000)⟩, ⟨areaIndex (3,5,7),true,(245723/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(319537/1000000)⟩, ⟨areaIndex (4,7,9),true,(23833/200000)⟩, ⟨areaIndex (0,4,7),true,(10391/31250)⟩,
   ⟨areaIndex (5,7,9),true,(301121/1000000)⟩, ⟨areaIndex (0,5,9),true,(83383/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 141) (u := 0)
    (index := areaIndex (3,7,8)) (low := (93/1000))
    (high := (92229/1000000)) hb10
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmppmmmStage0
