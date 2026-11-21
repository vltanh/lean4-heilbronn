module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpppmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(837971/1000000)), ((21139/200000),(57397/100000)), ((206651/500000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((11329/50000),(7533/10000)), ((119863/1000000),(667273/1000000)), ((30113/125000),(907/1000)), ((35959/100000),(907/1000)), ((593371/1000000),(1)), ((119863/1000000),(374243/500000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) false,
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,3,4),false,(865697549/1000000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(293619/500000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (0,2,4),false,(846296644443/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(898825378733/1000000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (865697549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (293619/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (846296644443/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (898825378733/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 7 1 3 4 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 7 1 3 4 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (1,3,4,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,4,7,9)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,3,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (3,4,8,9)

def clause14 : Clause := [(relation14.index facts false).getD []]

def terms15 : SignedPoly := [((1),[(3,4,7),(3,4,5)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(3,5,7)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 7) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[(1,3,4),(3,4,9)]), ((-20164/15625),[(1,3,4)]), ((-20164/15625),[(1,4,9)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 1)
        (c := 2) (d := 9) (e := 3) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation19 : Relation := .fan (0,2,4) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (0,3,9) 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .fan (0,8,9) 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .fan (1,2,4) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (1,2,8) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (1,8,9) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (2,3,4) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,4,5) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (3,4,9) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,2,4,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def terms29 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation30 : Relation := .plucker ⟨3,1,4,8,9⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 37, 21],⟨areaIndex (1,3,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 0,[7, 40, 22],⟨areaIndex (1,4,8),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 1,[48, 40, 45, 44, 5],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 2,[45, 38, 43, 40, 2],⟨areaIndex (1,4,7),true,(25833/250000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 24, 46, 34, 6],⟨areaIndex (1,3,9),true,(26791/250000)⟩⟩, .regular ⟨.polynomial 4,[37, 24, 36, 26, 6],⟨areaIndex (2,3,8),true,(13833/125000)⟩⟩,
   .regular ⟨.polynomial 5,[67, 29, 58, 48, 17],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩, .regular ⟨.polynomial 6,[49, 21, 43, 28, 7],⟨areaIndex (1,4,8),true,(130387/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[68, 31, 60, 49, 12],⟨areaIndex (0,3,5),true,(5503/50000)⟩⟩, .regular ⟨.polynomial 8,[48, 23, 42, 30, 7],⟨areaIndex (3,8,9),true,(19871/200000)⟩⟩,
   .regular ⟨.polynomial 9,[52, 60, 33, 69, 3, 65, 15],⟨areaIndex (0,4,7),true,(101791/1000000)⟩⟩, .regular ⟨.polynomial 10,[53, 36, 31, 56, 6, 39, 14],⟨areaIndex (2,3,7),true,(112327/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(112327/1000000)⟩, ⟨areaIndex (0,4,7),true,(101791/1000000)⟩, ⟨areaIndex (3,8,9),true,(19871/200000)⟩,
   ⟨areaIndex (0,3,5),true,(5503/50000)⟩, ⟨areaIndex (1,4,8),true,(130387/1000000)⟩, ⟨areaIndex (1,4,5),true,(4431/40000)⟩,
   ⟨areaIndex (2,3,8),true,(13833/125000)⟩, ⟨areaIndex (1,3,9),true,(26791/250000)⟩, ⟨areaIndex (1,4,7),true,(25833/250000)⟩,
   ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (1,4,8),false,(104461/200000)⟩, ⟨areaIndex (1,3,8),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[18, 4, 33],⟨areaIndex (1,3,8),false,(335459/500000)⟩⟩, .regular ⟨.polynomial 12,[9, 47, 28],⟨areaIndex (1,4,9),true,(72333/250000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 41, 35],⟨areaIndex (2,3,4),true,(37083/125000)⟩⟩, .regular ⟨.polynomial 14,[36, 5, 29],⟨areaIndex (3,4,9),true,(57071/200000)⟩⟩,
   .support 15 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [38, 17] ⟨areaIndex (3,5,7),true,(119717/1000000)⟩, .regular ⟨.polynomial 16,[40],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 17,[47],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[32, 7, 74, 77, 71, 48, 42],⟨areaIndex (4,5,7),true,(13149/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[32, 48, 9, 78, 73, 50, 4],⟨areaIndex (3,7,9),true,(134577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[33, 49, 10, 79, 68, 45, 35],⟨areaIndex (7,8,9),true,(113439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, true⟩,[33, 43, 73, 76, 32, 31],⟨areaIndex (0,8,9),false,(773519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 1, 71, 72, 85, 67, 66],⟨areaIndex (1,2,7),true,(57681/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(57681/500000)⟩, ⟨areaIndex (0,8,9),false,(773519/1000000)⟩, ⟨areaIndex (7,8,9),true,(113439/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(134577/1000000)⟩, ⟨areaIndex (4,5,7),true,(13149/100000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (3,5,7),true,(119717/1000000)⟩, ⟨areaIndex (3,4,9),true,(57071/200000)⟩,
   ⟨areaIndex (2,3,4),true,(37083/125000)⟩, ⟨areaIndex (1,4,9),true,(72333/250000)⟩, ⟨areaIndex (1,3,8),false,(335459/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[31, 52, 20, 0, 57, 48, 38],⟨areaIndex (7,8,9),true,(57647/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[31, 46, 17, 64, 85, 16, 77],⟨areaIndex (0,5,8),true,(95487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[32, 47, 18, 65, 21, 10],⟨areaIndex (3,8,9),true,(100167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[14, 45, 62, 67, 88, 83, 78],⟨areaIndex (0,4,7),true,(60271/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[15, 46, 63, 68, 88, 19, 2],⟨areaIndex (0,5,7),true,(95709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[16, 47, 64, 69, 71, 21],⟨areaIndex (1,4,7),true,(114273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[11, 51, 57, 24, 87, 40, 39],⟨areaIndex (0,8,9),false,(742619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[12, 52, 58, 25, 39, 38],⟨areaIndex (1,2,8),false,(332621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[14, 15, 58, 20, 13, 33],⟨areaIndex (3,4,7),false,(303331/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[34, 50, 52, 54, 88, 5, 4],⟨areaIndex (0,7,8),true,(97817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[35, 51, 53, 55, 19, 65],⟨areaIndex (2,3,8),true,(28369/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 51, 53, 56, 26, 87, 6],⟨areaIndex (0,5,8),true,(9603/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(9603/100000)⟩, ⟨areaIndex (2,3,8),true,(28369/250000)⟩, ⟨areaIndex (0,7,8),true,(97817/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(303331/500000)⟩, ⟨areaIndex (1,2,8),false,(332621/500000)⟩, ⟨areaIndex (0,8,9),false,(742619/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(114273/1000000)⟩, ⟨areaIndex (0,5,7),true,(95709/1000000)⟩, ⟨areaIndex (0,4,7),true,(60271/500000)⟩,
   ⟨areaIndex (3,8,9),true,(100167/1000000)⟩, ⟨areaIndex (0,5,8),true,(95487/1000000)⟩, ⟨areaIndex (7,8,9),true,(57647/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[36, 50, 9, 57, 42, 31],⟨areaIndex (1,3,8),false,(640261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,4, true⟩,[37, 51, 10, 58, 79, 23],⟨areaIndex (1,4,8),true,(32943/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[38, 52, 11, 59, 26, 66, 63],⟨areaIndex (2,7,8),true,(95589/1000000)⟩⟩, .support 18 ⟨areaIndex (1,3,4), areaIndex (3,4,9), areaIndex (1,4,9), (20164/15625)⟩ [81, 39] ⟨areaIndex (1,4,9),true,(160391/500000)⟩,
   .regular ⟨.polynomial 19,[98, 12, 68],⟨areaIndex (0,2,4),true,(153271/500000)⟩⟩, .regular ⟨.polynomial 20,[96, 89, 20],⟨areaIndex (0,3,9),true,(320577/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 90, 17],⟨areaIndex (0,8,9),true,(306111/1000000)⟩⟩, .regular ⟨.polynomial 22,[19, 13, 71],⟨areaIndex (1,2,4),true,(64527/200000)⟩⟩,
   .regular ⟨.polynomial 23,[20, 79, 5],⟨areaIndex (1,2,8),true,(303951/1000000)⟩⟩, .regular ⟨.polynomial 24,[80, 79, 20],⟨areaIndex (1,8,9),true,(150647/500000)⟩⟩,
   .regular ⟨.polynomial 25,[11, 73, 67],⟨areaIndex (2,3,4),true,(74869/250000)⟩⟩, .regular ⟨.polynomial 26,[75, 73, 27],⟨areaIndex (2,4,5),true,(31749/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(31749/100000)⟩, ⟨areaIndex (2,3,4),true,(74869/250000)⟩, ⟨areaIndex (1,8,9),true,(150647/500000)⟩,
   ⟨areaIndex (1,2,8),true,(303951/1000000)⟩, ⟨areaIndex (1,2,4),true,(64527/200000)⟩, ⟨areaIndex (0,8,9),true,(306111/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(320577/1000000)⟩, ⟨areaIndex (0,2,4),true,(153271/500000)⟩, ⟨areaIndex (1,4,9),true,(160391/500000)⟩,
   ⟨areaIndex (2,7,8),true,(95589/1000000)⟩, ⟨areaIndex (1,4,8),true,(32943/250000)⟩, ⟨areaIndex (1,3,8),false,(640261/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[69, 21, 62],⟨areaIndex (3,4,9),true,(286167/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 44, 92, 91, 52],⟨areaIndex (1,2,3),true,(110831/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[92, 85, 90, 12, 13],⟨areaIndex (1,4,7),true,(59973/500000)⟩⟩, .regular ⟨.polynomial 3,[1, 2, 93, 81, 32],⟨areaIndex (1,3,9),true,(66753/500000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 71, 83, 73, 53],⟨areaIndex (2,3,8),true,(28481/250000)⟩⟩, .regular ⟨.polynomial 6,[95, 67, 13, 74, 53],⟨areaIndex (1,4,8),true,(67993/500000)⟩⟩,
   .regular ⟨.polynomial 8,[93, 68, 8, 75, 52],⟨areaIndex (3,8,9),true,(4133/40000)⟩⟩, .regular ⟨.polynomial 10,[97, 80, 6, 31, 3, 83, 58],⟨areaIndex (2,3,7),true,(122967/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[32, 5, 84],⟨areaIndex (1,2,4),true,(82077/250000)⟩⟩, .regular ⟨.polynomial 13,[4, 84, 78],⟨areaIndex (2,3,4),true,(74981/250000)⟩⟩,
   .regular ⟨.polynomial 14,[79, 3, 72],⟨areaIndex (3,4,9),true,(11573/40000)⟩⟩, .support 29 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [14, 22] ⟨areaIndex (1,2,3),true,(56859/500000)⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(56859/500000)⟩, ⟨areaIndex (3,4,9),true,(11573/40000)⟩, ⟨areaIndex (2,3,4),true,(74981/250000)⟩,
   ⟨areaIndex (1,2,4),true,(82077/250000)⟩, ⟨areaIndex (2,3,7),true,(122967/1000000)⟩, ⟨areaIndex (3,8,9),true,(4133/40000)⟩,
   ⟨areaIndex (1,4,8),true,(67993/500000)⟩, ⟨areaIndex (2,3,8),true,(28481/250000)⟩, ⟨areaIndex (1,3,9),true,(66753/500000)⟩,
   ⟨areaIndex (1,4,7),true,(59973/500000)⟩, ⟨areaIndex (1,2,3),true,(110831/1000000)⟩, ⟨areaIndex (3,4,9),true,(286167/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 17,[12],⟨areaIndex (2,3,4),false,(68251/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[74, 5, 116, 119, 113, 13, 84],⟨areaIndex (4,5,7),true,(8467/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[74, 90, 34, 120, 20, 92, 3],⟨areaIndex (3,7,9),true,(69791/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[75, 91, 35, 121, 20, 87, 77],⟨areaIndex (7,8,9),true,(58209/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[33, 0, 112, 30, 126, 19, 107],⟨areaIndex (1,2,7),true,(119417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[72, 93, 14, 0, 19, 89, 79],⟨areaIndex (7,8,9),true,(58983/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,4, true⟩,[34, 27, 101, 1, 127, 25, 117],⟨areaIndex (0,4,7),true,(124677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[73, 88, 13, 106, 15, 8],⟨areaIndex (3,8,9),true,(20829/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[31, 86, 103, 108, 128, 59, 32],⟨areaIndex (0,5,7),true,(47959/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[32, 87, 104, 109, 111, 15],⟨areaIndex (1,4,7),true,(60279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[9, 91, 97, 17, 127, 80, 79],⟨areaIndex (0,8,9),false,(45929/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[10, 92, 98, 18, 79, 78],⟨areaIndex (1,2,8),false,(329501/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(329501/500000)⟩, ⟨areaIndex (0,8,9),false,(45929/62500)⟩, ⟨areaIndex (1,4,7),true,(60279/500000)⟩,
   ⟨areaIndex (0,5,7),true,(47959/500000)⟩, ⟨areaIndex (3,8,9),true,(20829/200000)⟩, ⟨areaIndex (0,4,7),true,(124677/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(58983/500000)⟩, ⟨areaIndex (1,2,7),true,(119417/1000000)⟩, ⟨areaIndex (7,8,9),true,(58209/500000)⟩,
   ⟨areaIndex (3,7,9),true,(69791/500000)⟩, ⟨areaIndex (4,5,7),true,(8467/62500)⟩, ⟨areaIndex (2,3,4),false,(68251/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[11, 93, 99, 19, 12, 78],⟨areaIndex (1,3,8),false,(635091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[12, 94, 100, 20, 16, 115],⟨areaIndex (1,4,8),true,(139301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[56, 57, 100, 18, 13, 75],⟨areaIndex (3,4,7),false,(7221/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[76, 92, 94, 96, 130, 8, 6],⟨areaIndex (0,7,8),true,(24627/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[77, 93, 95, 97, 18, 107],⟨areaIndex (2,3,8),true,(28499/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 93, 95, 98, 68, 129, 8],⟨areaIndex (0,5,8),true,(12027/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[78, 92, 10, 99, 22, 106, 103],⟨areaIndex (2,7,8),true,(19403/200000)⟩⟩, .regular ⟨.polynomial 19,[137, 12, 107],⟨areaIndex (0,2,4),true,(310677/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[135, 128, 17],⟨areaIndex (0,3,9),true,(162791/500000)⟩⟩, .regular ⟨.polynomial 22,[16, 11, 109],⟨areaIndex (1,2,4),true,(13319/40000)⟩⟩,
   .regular ⟨.polynomial 23,[17, 117, 3],⟨areaIndex (1,2,8),true,(38679/125000)⟩⟩, .regular ⟨.polynomial 24,[118, 117, 17],⟨areaIndex (1,8,9),true,(151983/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(151983/500000)⟩, ⟨areaIndex (1,2,8),true,(38679/125000)⟩, ⟨areaIndex (1,2,4),true,(13319/40000)⟩,
   ⟨areaIndex (0,3,9),true,(162791/500000)⟩, ⟨areaIndex (0,2,4),true,(310677/1000000)⟩, ⟨areaIndex (2,7,8),true,(19403/200000)⟩,
   ⟨areaIndex (0,5,8),true,(12027/125000)⟩, ⟨areaIndex (2,3,8),true,(28499/250000)⟩, ⟨areaIndex (0,7,8),true,(24627/250000)⟩,
   ⟨areaIndex (3,4,7),false,(7221/12500)⟩, ⟨areaIndex (1,4,8),true,(139301/1000000)⟩, ⟨areaIndex (1,3,8),false,(635091/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 25,[7, 111, 105],⟨areaIndex (2,3,4),true,(74999/250000)⟩⟩, .regular ⟨.polynomial 26,[113, 111, 23],⟨areaIndex (2,4,5),true,(5023/15625)⟩⟩,
   .regular ⟨.polynomial 27,[107, 18, 100],⟨areaIndex (3,4,9),true,(58029/200000)⟩⟩, .regular ⟨.polynomial 1,[5, 35, 130, 129, 90],⟨areaIndex (1,2,3),true,(60939/500000)⟩⟩,
   .regular ⟨.polynomial 2,[130, 123, 128, 14, 15],⟨areaIndex (1,4,7),true,(4881/40000)⟩⟩, .regular ⟨.polynomial 3,[1, 2, 131, 119, 28],⟨areaIndex (1,3,9),true,(146377/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[129, 3, 0, 111, 96],⟨areaIndex (3,8,9),true,(105739/1000000)⟩⟩, .regular ⟨.polynomial 4,[6, 110, 122, 112, 92],⟨areaIndex (2,3,8),true,(114007/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 113, 134, 119, 31],⟨areaIndex (1,4,8),true,(139937/1000000)⟩⟩, .regular ⟨.polynomial 10,[135, 118, 6, 28, 3, 121, 96],⟨areaIndex (2,3,7),true,(25227/200000)⟩⟩,
   .regular ⟨.polynomial 28,[29, 5, 122],⟨areaIndex (1,2,4),true,(167221/500000)⟩⟩, .regular ⟨.polynomial 13,[3, 122, 116],⟨areaIndex (2,3,4),true,(300007/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(300007/1000000)⟩, ⟨areaIndex (1,2,4),true,(167221/500000)⟩, ⟨areaIndex (2,3,7),true,(25227/200000)⟩,
   ⟨areaIndex (1,4,8),true,(139937/1000000)⟩, ⟨areaIndex (2,3,8),true,(114007/1000000)⟩, ⟨areaIndex (3,8,9),true,(105739/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(146377/1000000)⟩, ⟨areaIndex (1,4,7),true,(4881/40000)⟩, ⟨areaIndex (1,2,3),true,(60939/500000)⟩,
   ⟨areaIndex (3,4,9),true,(58029/200000)⟩, ⟨areaIndex (2,4,5),true,(5023/15625)⟩, ⟨areaIndex (2,3,4),true,(74999/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 14,[117, 5, 110],⟨areaIndex (3,4,9),true,(291739/1000000)⟩⟩, .regular ⟨.polynomial 17,[11],⟨areaIndex (2,3,4),false,(10602/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[111, 4, 153, 156, 150, 12, 121],⟨areaIndex (4,5,7),true,(33971/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[111, 127, 32, 157, 18, 129, 2],⟨areaIndex (3,7,9),true,(70199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[29, 34, 148, 24, 162, 17, 143],⟨areaIndex (1,2,7),true,(12039/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[108, 129, 12, 0, 17, 125, 115],⟨areaIndex (7,8,9),true,(118287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,4, true⟩,[30, 23, 137, 1, 163, 22, 153],⟨areaIndex (0,4,7),true,(31397/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[109, 124, 10, 142, 13, 6],⟨areaIndex (3,8,9),true,(26559/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[31, 122, 139, 144, 164, 95, 26],⟨areaIndex (0,5,7),true,(95969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[32, 123, 140, 145, 147, 12],⟨areaIndex (1,4,7),true,(61059/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[8, 127, 133, 14, 163, 116, 115],⟨areaIndex (0,8,9),false,(734011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[9, 128, 134, 15, 115, 114],⟨areaIndex (1,2,8),false,(164579/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(164579/250000)⟩, ⟨areaIndex (0,8,9),false,(734011/1000000)⟩, ⟨areaIndex (1,4,7),true,(61059/500000)⟩,
   ⟨areaIndex (0,5,7),true,(95969/1000000)⟩, ⟨areaIndex (3,8,9),true,(26559/250000)⟩, ⟨areaIndex (0,4,7),true,(31397/250000)⟩,
   ⟨areaIndex (7,8,9),true,(118287/1000000)⟩, ⟨areaIndex (1,2,7),true,(12039/100000)⟩, ⟨areaIndex (3,7,9),true,(70199/500000)⟩,
   ⟨areaIndex (4,5,7),true,(33971/250000)⟩, ⟨areaIndex (2,3,4),false,(10602/15625)⟩, ⟨areaIndex (3,4,9),true,(291739/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[10, 129, 135, 16, 20, 114],⟨areaIndex (1,3,8),false,(632451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[11, 130, 136, 17, 14, 151],⟨areaIndex (1,4,8),true,(140959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[92, 93, 136, 16, 12, 111],⟨areaIndex (3,4,7),false,(143619/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[112, 128, 130, 132, 166, 8, 6],⟨areaIndex (0,7,8),true,(98661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[113, 129, 131, 133, 16, 143],⟨areaIndex (2,3,8),true,(114009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 129, 131, 134, 104, 165, 8],⟨areaIndex (0,5,8),true,(48121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[114, 128, 10, 135, 20, 142, 139],⟨areaIndex (2,7,8),true,(609/6250)⟩⟩, .regular ⟨.polynomial 19,[173, 12, 143],⟨areaIndex (0,2,4),true,(77897/250000)⟩⟩,
   .regular ⟨.polynomial 20,[171, 164, 16],⟨areaIndex (0,3,9),true,(163199/500000)⟩⟩, .regular ⟨.polynomial 22,[16, 11, 145],⟨areaIndex (1,2,4),true,(83877/250000)⟩⟩,
   .regular ⟨.polynomial 23,[17, 153, 3],⟨areaIndex (1,2,8),true,(31083/100000)⟩⟩, .regular ⟨.polynomial 24,[154, 153, 17],⟨areaIndex (1,8,9),true,(304287/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(304287/1000000)⟩, ⟨areaIndex (1,2,8),true,(31083/100000)⟩, ⟨areaIndex (1,2,4),true,(83877/250000)⟩,
   ⟨areaIndex (0,3,9),true,(163199/500000)⟩, ⟨areaIndex (0,2,4),true,(77897/250000)⟩, ⟨areaIndex (2,7,8),true,(609/6250)⟩,
   ⟨areaIndex (0,5,8),true,(48121/500000)⟩, ⟨areaIndex (2,3,8),true,(114009/1000000)⟩, ⟨areaIndex (0,7,8),true,(98661/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(143619/250000)⟩, ⟨areaIndex (1,4,8),true,(140959/1000000)⟩, ⟨areaIndex (1,3,8),false,(632451/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 26,[148, 146, 21],⟨areaIndex (2,4,5),true,(80471/250000)⟩⟩, .regular ⟨.polynomial 27,[142, 17, 135],⟨areaIndex (3,4,9),true,(73059/250000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 32, 165, 164, 125],⟨areaIndex (1,2,3),true,(31771/250000)⟩⟩, .regular ⟨.polynomial 2,[165, 158, 163, 13, 14],⟨areaIndex (1,4,7),true,(61389/500000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 2, 166, 154, 26],⟨areaIndex (1,3,9),true,(74927/500000)⟩⟩, .regular ⟨.polynomial 30,[164, 3, 0, 146, 131],⟨areaIndex (3,8,9),true,(106753/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 147, 168, 153, 28],⟨areaIndex (1,4,8),true,(28221/200000)⟩⟩, .regular ⟨.polynomial 10,[169, 152, 5, 26, 2, 155, 130],⟨areaIndex (2,3,7),true,(127093/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[27, 4, 156],⟨areaIndex (1,2,4),true,(42021/125000)⟩⟩, .regular ⟨.polynomial 14,[150, 3, 143],⟨areaIndex (3,4,9),true,(292753/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[9],⟨areaIndex (2,3,4),false,(169529/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[144, 3, 186, 189, 183, 10, 154],⟨areaIndex (4,5,7),true,(135927/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(135927/1000000)⟩, ⟨areaIndex (2,3,4),false,(169529/250000)⟩, ⟨areaIndex (3,4,9),true,(292753/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(42021/125000)⟩, ⟨areaIndex (2,3,7),true,(127093/1000000)⟩, ⟨areaIndex (1,4,8),true,(28221/200000)⟩,
   ⟨areaIndex (3,8,9),true,(106753/1000000)⟩, ⟨areaIndex (1,3,9),true,(74927/500000)⟩, ⟨areaIndex (1,4,7),true,(61389/500000)⟩,
   ⟨areaIndex (1,2,3),true,(31771/250000)⟩, ⟨areaIndex (3,4,9),true,(73059/250000)⟩, ⟨areaIndex (2,4,5),true,(80471/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[144, 160, 29, 190, 15, 162, 2],⟨areaIndex (3,7,9),true,(140599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[26, 31, 181, 21, 195, 14, 176],⟨areaIndex (1,2,7),true,(120599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[141, 162, 10, 0, 14, 158, 148],⟨areaIndex (7,8,9),true,(4733/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,4, true⟩,[27, 20, 170, 1, 196, 19, 186],⟨areaIndex (0,4,7),true,(62879/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[142, 157, 9, 175, 11, 6],⟨areaIndex (3,8,9),true,(53457/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[28, 155, 172, 177, 197, 128, 23],⟨areaIndex (0,5,7),true,(19197/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[29, 156, 173, 178, 180, 11],⟨areaIndex (1,4,7),true,(122799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[8, 160, 166, 26, 196, 149, 148],⟨areaIndex (0,8,9),false,(366961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[9, 161, 167, 27, 148, 147],⟨areaIndex (1,2,8),false,(131649/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[10, 162, 168, 28, 18, 147],⟨areaIndex (1,3,8),false,(315789/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[11, 163, 169, 29, 13, 184],⟨areaIndex (1,4,8),true,(70641/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[125, 126, 169, 15, 12, 144],⟨areaIndex (3,4,7),false,(35879/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(35879/62500)⟩, ⟨areaIndex (1,4,8),true,(70641/500000)⟩, ⟨areaIndex (1,3,8),false,(315789/500000)⟩,
   ⟨areaIndex (1,2,8),false,(131649/200000)⟩, ⟨areaIndex (0,8,9),false,(366961/500000)⟩, ⟨areaIndex (1,4,7),true,(122799/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(19197/200000)⟩, ⟨areaIndex (3,8,9),true,(53457/500000)⟩, ⟨areaIndex (0,4,7),true,(62879/500000)⟩,
   ⟨areaIndex (7,8,9),true,(4733/40000)⟩, ⟨areaIndex (1,2,7),true,(120599/1000000)⟩, ⟨areaIndex (3,7,9),true,(140599/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[145, 161, 163, 165, 199, 8, 6],⟨areaIndex (0,7,8),true,(98691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 161, 163, 166, 136, 197, 7],⟨areaIndex (0,5,8),true,(96247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[146, 160, 9, 167, 18, 174, 171],⟨areaIndex (2,7,8),true,(3049/31250)⟩⟩, .regular ⟨.polynomial 19,[205, 11, 175],⟨areaIndex (0,2,4),true,(155879/500000)⟩⟩,
   .regular ⟨.polynomial 20,[203, 196, 15],⟨areaIndex (0,3,9),true,(326599/1000000)⟩⟩, .regular ⟨.polynomial 22,[15, 10, 177],⟨areaIndex (1,2,4),true,(168199/500000)⟩⟩,
   .regular ⟨.polynomial 23,[16, 185, 3],⟨areaIndex (1,2,8),true,(311167/1000000)⟩⟩, .regular ⟨.polynomial 24,[186, 185, 16],⟨areaIndex (1,8,9),true,(12173/40000)⟩⟩,
   .regular ⟨.polynomial 26,[180, 178, 20],⟨areaIndex (2,4,5),true,(321927/1000000)⟩⟩, .regular ⟨.polynomial 27,[174, 16, 167],⟨areaIndex (3,4,9),true,(146457/500000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 29, 197, 196, 157],⟨areaIndex (1,2,3),true,(64269/500000)⟩⟩, .regular ⟨.polynomial 2,[197, 190, 195, 12, 13],⟨areaIndex (1,4,7),true,(24599/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(24599/200000)⟩, ⟨areaIndex (1,2,3),true,(64269/500000)⟩, ⟨areaIndex (3,4,9),true,(146457/500000)⟩,
   ⟨areaIndex (2,4,5),true,(321927/1000000)⟩, ⟨areaIndex (1,8,9),true,(12173/40000)⟩, ⟨areaIndex (1,2,8),true,(311167/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(168199/500000)⟩, ⟨areaIndex (0,3,9),true,(326599/1000000)⟩, ⟨areaIndex (0,2,4),true,(155879/500000)⟩,
   ⟨areaIndex (2,7,8),true,(3049/31250)⟩, ⟨areaIndex (0,5,8),true,(96247/1000000)⟩, ⟨areaIndex (0,7,8),true,(98691/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 3,[1, 2, 198, 186, 25],⟨areaIndex (1,3,9),true,(1507/10000)⟩⟩, .regular ⟨.polynomial 30,[196, 3, 0, 178, 163],⟨areaIndex (3,8,9),true,(107053/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 179, 200, 185, 27],⟨areaIndex (1,4,8),true,(141313/1000000)⟩⟩, .regular ⟨.polynomial 10,[201, 184, 5, 25, 2, 187, 162],⟨areaIndex (2,3,7),true,(127341/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[26, 4, 188],⟨areaIndex (1,2,4),true,(168297/500000)⟩⟩, .regular ⟨.polynomial 14,[182, 3, 175],⟨areaIndex (3,4,9),true,(293053/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[9],⟨areaIndex (2,3,4),false,(678073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[176, 3, 218, 221, 215, 10, 186],⟨areaIndex (4,5,7),true,(135931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[176, 192, 28, 222, 15, 194, 2],⟨areaIndex (3,7,9),true,(70327/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[25, 30, 213, 20, 227, 14, 208],⟨areaIndex (1,2,7),true,(24129/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[173, 194, 10, 0, 14, 190, 180],⟨areaIndex (7,8,9),true,(11833/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,4, true⟩,[26, 20, 202, 1, 228, 19, 218],⟨areaIndex (0,4,7),true,(31447/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(31447/250000)⟩, ⟨areaIndex (7,8,9),true,(11833/100000)⟩, ⟨areaIndex (1,2,7),true,(24129/200000)⟩,
   ⟨areaIndex (3,7,9),true,(70327/500000)⟩, ⟨areaIndex (4,5,7),true,(135931/1000000)⟩, ⟨areaIndex (2,3,4),false,(678073/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(293053/1000000)⟩, ⟨areaIndex (1,2,4),true,(168297/500000)⟩, ⟨areaIndex (2,3,7),true,(127341/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(141313/1000000)⟩, ⟨areaIndex (3,8,9),true,(107053/1000000)⟩, ⟨areaIndex (1,3,9),true,(1507/10000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[174, 189, 9, 207, 11, 6],⟨areaIndex (3,8,9),true,(13387/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[27, 187, 204, 209, 229, 160, 23],⟨areaIndex (0,5,7),true,(9599/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[28, 188, 205, 210, 212, 11],⟨areaIndex (1,4,7),true,(123/1000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[8, 192, 198, 58, 228, 181, 180],⟨areaIndex (0,8,9),false,(733913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[9, 193, 199, 59, 180, 179],⟨areaIndex (1,2,8),false,(658237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[10, 194, 200, 60, 18, 179],⟨areaIndex (1,3,8),false,(315681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[11, 195, 201, 61, 13, 216],⟨areaIndex (1,4,8),true,(141349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[157, 158, 201, 15, 12, 176],⟨areaIndex (3,4,7),false,(287001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[177, 193, 195, 197, 231, 8, 6],⟨areaIndex (0,7,8),true,(98697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 193, 195, 198, 168, 229, 7],⟨areaIndex (0,5,8),true,(12031/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[178, 192, 9, 199, 18, 206, 203],⟨areaIndex (2,7,8),true,(97601/1000000)⟩⟩, .regular ⟨.polynomial 19,[237, 11, 207],⟨areaIndex (0,2,4),true,(77947/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(77947/250000)⟩, ⟨areaIndex (2,7,8),true,(97601/1000000)⟩, ⟨areaIndex (0,5,8),true,(12031/125000)⟩,
   ⟨areaIndex (0,7,8),true,(98697/1000000)⟩, ⟨areaIndex (3,4,7),false,(287001/500000)⟩, ⟨areaIndex (1,4,8),true,(141349/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(315681/500000)⟩, ⟨areaIndex (1,2,8),false,(658237/1000000)⟩, ⟨areaIndex (0,8,9),false,(733913/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(123/1000)⟩, ⟨areaIndex (0,5,7),true,(9599/100000)⟩, ⟨areaIndex (3,8,9),true,(13387/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 20,[235, 228, 15],⟨areaIndex (0,3,9),true,(163327/500000)⟩⟩, .regular ⟨.polynomial 22,[15, 10, 209],⟨areaIndex (1,2,4),true,(67329/200000)⟩⟩,
   .regular ⟨.polynomial 23,[16, 217, 3],⟨areaIndex (1,2,8),true,(155623/500000)⟩⟩, .regular ⟨.polynomial 26,[211, 209, 19],⟨areaIndex (2,4,5),true,(321931/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[205, 15, 198],⟨areaIndex (3,4,9),true,(36637/125000)⟩⟩, .regular ⟨.polynomial 1,[3, 28, 228, 227, 188],⟨areaIndex (1,2,3),true,(64449/500000)⟩⟩,
   .regular ⟨.polynomial 2,[228, 221, 226, 11, 12],⟨areaIndex (1,4,7),true,(123047/1000000)⟩⟩, .regular ⟨.polynomial 3,[1, 2, 229, 217, 24],⟨areaIndex (1,3,9),true,(1509/10000)⟩⟩,
   .regular ⟨.polynomial 30,[227, 3, 0, 209, 194],⟨areaIndex (3,8,9),true,(10713/100000)⟩⟩, .regular ⟨.polynomial 31,[7, 210, 231, 216, 26],⟨areaIndex (1,4,8),true,(35339/250000)⟩⟩,
   .regular ⟨.polynomial 10,[232, 215, 5, 24, 2, 218, 193],⟨areaIndex (2,3,7),true,(63701/500000)⟩⟩, .regular ⟨.polynomial 28,[25, 4, 219],⟨areaIndex (1,2,4),true,(84173/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(84173/250000)⟩, ⟨areaIndex (2,3,7),true,(63701/500000)⟩, ⟨areaIndex (1,4,8),true,(35339/250000)⟩,
   ⟨areaIndex (3,8,9),true,(10713/100000)⟩, ⟨areaIndex (1,3,9),true,(1509/10000)⟩, ⟨areaIndex (1,4,7),true,(123047/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(64449/500000)⟩, ⟨areaIndex (3,4,9),true,(36637/125000)⟩, ⟨areaIndex (2,4,5),true,(321931/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(155623/500000)⟩, ⟨areaIndex (1,2,4),true,(67329/200000)⟩, ⟨areaIndex (0,3,9),true,(163327/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 14,[213, 3, 206],⟨areaIndex (3,4,9),true,(29313/100000)⟩⟩, .regular ⟨.polynomial 17,[9],⟨areaIndex (2,3,4),false,(678069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[207, 3, 249, 252, 246, 10, 217],⟨areaIndex (4,5,7),true,(33983/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[207, 223, 27, 253, 14, 225, 2],⟨areaIndex (3,7,9),true,(35167/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[24, 29, 244, 19, 258, 13, 239],⟨areaIndex (1,2,7),true,(24131/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,4, true⟩,[24, 18, 232, 0, 258, 17, 248],⟨areaIndex (0,4,7),true,(62897/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[204, 219, 8, 237, 10, 5],⟨areaIndex (3,8,9),true,(107141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[25, 217, 234, 239, 259, 190, 21],⟨areaIndex (0,5,7),true,(95991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[26, 218, 235, 240, 242, 10],⟨areaIndex (1,4,7),true,(15381/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[7, 222, 228, 88, 258, 211, 210],⟨areaIndex (0,8,9),false,(91739/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[8, 223, 229, 89, 16, 208],⟨areaIndex (1,3,8),false,(631311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[9, 224, 230, 90, 11, 245],⟨areaIndex (1,4,8),true,(141363/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(141363/1000000)⟩, ⟨areaIndex (1,3,8),false,(631311/1000000)⟩, ⟨areaIndex (0,8,9),false,(91739/125000)⟩,
   ⟨areaIndex (1,4,7),true,(15381/125000)⟩, ⟨areaIndex (0,5,7),true,(95991/1000000)⟩, ⟨areaIndex (3,8,9),true,(107141/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(62897/500000)⟩, ⟨areaIndex (1,2,7),true,(24131/200000)⟩, ⟨areaIndex (3,7,9),true,(35167/250000)⟩,
   ⟨areaIndex (4,5,7),true,(33983/250000)⟩, ⟨areaIndex (2,3,4),false,(678069/1000000)⟩, ⟨areaIndex (3,4,9),true,(29313/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[205, 221, 223, 225, 259, 6, 4],⟨areaIndex (0,7,8),true,(49349/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[205, 219, 6, 226, 14, 233, 230],⟨areaIndex (2,7,8),true,(9761/100000)⟩⟩,
   .regular ⟨.polynomial 19,[264, 8, 234],⟨areaIndex (0,2,4),true,(155897/500000)⟩⟩, .regular ⟨.polynomial 20,[262, 255, 11],⟨areaIndex (0,3,9),true,(81667/250000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 7, 236],⟨areaIndex (1,2,4),true,(336703/1000000)⟩⟩, .regular ⟨.polynomial 23,[12, 244, 3],⟨areaIndex (1,2,8),true,(62253/200000)⟩⟩,
   .regular ⟨.polynomial 26,[238, 236, 15],⟨areaIndex (2,4,5),true,(80483/250000)⟩⟩, .regular ⟨.polynomial 27,[232, 12, 225],⟨areaIndex (3,4,9),true,(293141/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 24, 255, 254, 215],⟨areaIndex (1,2,3),true,(128983/1000000)⟩⟩, .regular ⟨.polynomial 2,[255, 248, 253, 9, 10],⟨areaIndex (1,4,7),true,(123059/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 2, 256, 244, 20],⟨areaIndex (1,3,9),true,(75473/500000)⟩⟩, .regular ⟨.polynomial 30,[254, 3, 0, 236, 221],⟨areaIndex (3,8,9),true,(107149/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(107149/1000000)⟩, ⟨areaIndex (1,3,9),true,(75473/500000)⟩, ⟨areaIndex (1,4,7),true,(123059/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(128983/1000000)⟩, ⟨areaIndex (3,4,9),true,(293141/1000000)⟩, ⟨areaIndex (2,4,5),true,(80483/250000)⟩,
   ⟨areaIndex (1,2,8),true,(62253/200000)⟩, ⟨areaIndex (1,2,4),true,(336703/1000000)⟩, ⟨areaIndex (0,3,9),true,(81667/250000)⟩,
   ⟨areaIndex (0,2,4),true,(155897/500000)⟩, ⟨areaIndex (2,7,8),true,(9761/100000)⟩, ⟨areaIndex (0,7,8),true,(49349/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 31,[7, 237, 258, 243, 22],⟨areaIndex (1,4,8),true,(28273/200000)⟩⟩, .regular ⟨.polynomial 28,[20, 3, 245],⟨areaIndex (1,2,4),true,(168357/500000)⟩⟩,
   .regular ⟨.polynomial 14,[239, 2, 232],⟨areaIndex (3,4,9),true,(293149/1000000)⟩⟩, .regular ⟨.polynomial 17,[8],⟨areaIndex (2,3,4),false,(169517/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[232, 248, 22, 278, 12, 250, 1],⟨areaIndex (3,7,9),true,(2198/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[19, 54, 269, 16, 283, 11, 264],⟨areaIndex (1,2,7),true,(60329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,4, true⟩,[49, 16, 257, 0, 283, 15, 273],⟨areaIndex (0,4,7),true,(25159/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[229, 244, 6, 262, 8, 4],⟨areaIndex (3,8,9),true,(107151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[4, 245, 251, 111, 11, 230],⟨areaIndex (1,3,8),false,(631299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[5, 246, 252, 112, 7, 267],⟨areaIndex (1,4,8),true,(70683/500000)⟩⟩,
   .regular ⟨.polynomial 20,[281, 274, 5],⟨areaIndex (0,3,9),true,(20417/62500)⟩⟩, .regular ⟨.polynomial 22,[5, 13, 255],⟨areaIndex (1,2,4),true,(336717/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(336717/1000000)⟩, ⟨areaIndex (0,3,9),true,(20417/62500)⟩, ⟨areaIndex (1,4,8),true,(70683/500000)⟩,
   ⟨areaIndex (1,3,8),false,(631299/1000000)⟩, ⟨areaIndex (3,8,9),true,(107151/1000000)⟩, ⟨areaIndex (0,4,7),true,(25159/200000)⟩,
   ⟨areaIndex (1,2,7),true,(60329/500000)⟩, ⟨areaIndex (3,7,9),true,(2198/15625)⟩, ⟨areaIndex (2,3,4),false,(169517/250000)⟩,
   ⟨areaIndex (3,4,9),true,(293149/1000000)⟩, ⟨areaIndex (1,2,4),true,(168357/500000)⟩, ⟨areaIndex (1,4,8),true,(28273/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 27,[249, 4, 242],⟨areaIndex (3,4,9),true,(293151/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 14, 272, 271, 232],⟨areaIndex (1,2,3),true,(129003/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[272, 265, 270, 4, 5],⟨areaIndex (1,4,7),true,(61531/500000)⟩⟩, .regular ⟨.polynomial 3,[1, 2, 273, 261, 11],⟨areaIndex (1,3,9),true,(150957/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[271, 3, 0, 253, 238],⟨areaIndex (3,8,9),true,(107153/1000000)⟩⟩, .regular ⟨.polynomial 31,[5, 254, 275, 260, 13],⟨areaIndex (1,4,8),true,(141367/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[276, 259, 5, 12, 2, 262, 237],⟨areaIndex (2,3,7),true,(127419/1000000)⟩⟩, .regular ⟨.polynomial 28,[13, 4, 263],⟨areaIndex (1,2,4),true,(4209/12500)⟩⟩,
   .regular ⟨.polynomial 14,[257, 3, 250],⟨areaIndex (3,4,9),true,(293153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[249, 265, 14, 295, 10, 267, 0],⟨areaIndex (3,7,9),true,(140673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[244, 259, 4, 277, 6, 1],⟨areaIndex (3,8,9),true,(53577/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[239, 253, 0, 260, 4, 267, 264],⟨areaIndex (2,7,8),true,(24403/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(24403/250000)⟩, ⟨areaIndex (3,8,9),true,(53577/500000)⟩, ⟨areaIndex (3,7,9),true,(140673/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(293153/1000000)⟩, ⟨areaIndex (1,2,4),true,(4209/12500)⟩, ⟨areaIndex (2,3,7),true,(127419/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(141367/1000000)⟩, ⟨areaIndex (3,8,9),true,(107153/1000000)⟩, ⟨areaIndex (1,3,9),true,(150957/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(61531/500000)⟩, ⟨areaIndex (1,2,3),true,(129003/1000000)⟩, ⟨areaIndex (3,4,9),true,(293151/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 20,[295, 288, 2],⟨areaIndex (0,3,9),true,(326673/1000000)⟩⟩, .regular ⟨.polynomial 23,[19, 276, 1],⟨areaIndex (1,2,8),true,(31127/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(31127/100000)⟩, ⟨areaIndex (0,3,9),true,(326673/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(326673/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(4209/12500)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(60329/500000)⟩,
   ⟨areaIndex (1,2,8),true,(31127/100000)⟩, ⟨areaIndex (1,4,8),true,(141367/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(24403/250000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state20.contains) = true := by decide +kernel
  intro e he
  exact hb21 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmmmmStage0
