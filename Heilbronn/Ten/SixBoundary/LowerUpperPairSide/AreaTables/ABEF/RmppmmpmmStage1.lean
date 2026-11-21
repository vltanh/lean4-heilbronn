module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmmpmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmpmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(20901/25000)), ((21139/200000),(283593/500000)), ((76939/200000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(283593/500000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((39739/200000),(750897/1000000)), ((119863/1000000),(14023/20000)), ((412313/1000000),(907/1000)), ((508943/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(19537/31250))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) false, Bracket.fact (0,2,8) true,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩,
   ⟨areaIndex (2,3,4),false,(434179/500000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(283593/500000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(11232458799/12500000000)⟩, ⟨areaIndex (0,1,9),false,(20343839377/25000000000)⟩,
   ⟨areaIndex (0,1,8),false,(4990848741/6250000000)⟩, ⟨areaIndex (0,1,4),false,(283593/500000)⟩, ⟨areaIndex (0,1,3),false,(5476796991/6250000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (434179/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (283593/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (11232458799/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (20343839377/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (4990848741/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (283593/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (5476796991/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation1 : Relation := .fan (3,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 7 1 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 7 1 3 4 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 7 3 4 5 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 7 1 3 4 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 5 8 1 3 4 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,1,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,2,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,3,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def terms23 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((1156/625),[(2,5,9)]), ((-1156/625),[(2,4,9)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,1,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,2,9) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,3,4) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,4,8) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (1,5,8) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (2,3,4) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,4,5) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,5,8) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (2,5,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 1 7 2 3 5 9

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 2 5 0 3 4 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 4 8 2 3 5 9

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 5 8 2 3 4 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def terms42 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .six 2 5 1 3 4 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 4 7 2 3 5 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,5,7,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 2 5 1 7 8 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (0,1,3) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (2,3,5) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 37, 20],⟨areaIndex (1,3,8),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 1,[3, 21, 19],⟨areaIndex (4,5,8),false,(79607/200000)⟩⟩,
   .regular ⟨.polynomial 2,[46, 41, 44, 43, 6],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 3,[58, 32, 55, 34, 13],⟨areaIndex (2,4,9),true,(231/2000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 23, 45, 33, 7],⟨areaIndex (1,3,9),true,(26709/250000)⟩⟩, .regular ⟨.polynomial 5,[46, 23, 45, 25, 7],⟨areaIndex (1,3,8),true,(176747/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[37, 24, 36, 26, 8],⟨areaIndex (2,3,8),true,(13833/125000)⟩⟩, .regular ⟨.polynomial 7,[37, 26, 36, 28, 10],⟨areaIndex (3,5,9),true,(20441/125000)⟩⟩,
   .regular ⟨.polynomial 8,[67, 29, 57, 49, 16],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩, .regular ⟨.polynomial 9,[67, 30, 58, 49, 14],⟨areaIndex (0,3,5),true,(113951/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[66, 30, 60, 47, 9],⟨areaIndex (0,4,8),true,(19871/200000)⟩⟩, .regular ⟨.polynomial 11,[48, 29, 45, 31, 10],⟨areaIndex (4,5,8),true,(19871/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(19871/200000)⟩, ⟨areaIndex (0,4,8),true,(19871/200000)⟩, ⟨areaIndex (0,3,5),true,(113951/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(4431/40000)⟩, ⟨areaIndex (3,5,9),true,(20441/125000)⟩, ⟨areaIndex (2,3,8),true,(13833/125000)⟩,
   ⟨areaIndex (1,3,8),true,(176747/1000000)⟩, ⟨areaIndex (1,3,9),true,(26709/250000)⟩, ⟨areaIndex (2,4,9),true,(231/2000)⟩,
   ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (4,5,8),false,(79607/200000)⟩, ⟨areaIndex (1,3,8),false,(104461/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[53, 60, 33, 69, 3, 63, 18],⟨areaIndex (0,4,7),true,(101791/1000000)⟩⟩, .regular ⟨.polynomial 13,[54, 58, 32, 70, 8, 0, 17],⟨areaIndex (0,3,7),true,(113343/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[35, 47, 32, 52, 34, 49, 12],⟨areaIndex (1,3,7),true,(54323/500000)⟩⟩, .regular ⟨.polynomial 15,[56, 37, 34, 58, 10, 42, 19],⟨areaIndex (2,3,7),true,(112293/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[35, 50, 52, 34, 11, 4, 23],⟨areaIndex (5,8,9),true,(127923/1000000)⟩⟩, .regular ⟨.polynomial 17,[74, 3, 2],⟨areaIndex (0,1,3),true,(314989/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[71, 4, 2],⟨areaIndex (0,2,3),true,(79659/250000)⟩⟩, .regular ⟨.polynomial 19,[69, 8, 39],⟨areaIndex (0,3,4),true,(57071/200000)⟩⟩,
   .regular ⟨.polynomial 20,[27, 14, 40],⟨areaIndex (1,4,8),false,(312279/500000)⟩⟩, .regular ⟨.polynomial 21,[14, 47, 41],⟨areaIndex (2,3,4),true,(37083/125000)⟩⟩,
   .regular ⟨.polynomial 22,[42, 40, 10],⟨areaIndex (3,4,5),true,(57071/200000)⟩⟩, .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [79, 2] ⟨areaIndex (0,1,4),true,(54333/500000)⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(54333/500000)⟩, ⟨areaIndex (3,4,5),true,(57071/200000)⟩, ⟨areaIndex (2,3,4),true,(37083/125000)⟩,
   ⟨areaIndex (1,4,8),false,(312279/500000)⟩, ⟨areaIndex (0,3,4),true,(57071/200000)⟩, ⟨areaIndex (0,2,3),true,(79659/250000)⟩,
   ⟨areaIndex (0,1,3),true,(314989/1000000)⟩, ⟨areaIndex (5,8,9),true,(127923/1000000)⟩, ⟨areaIndex (2,3,7),true,(112293/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(54323/500000)⟩, ⟨areaIndex (0,3,7),true,(113343/1000000)⟩, ⟨areaIndex (0,4,7),true,(101791/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[1],⟨areaIndex (2,3,5),false,(142929/200000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,4,5),false,(87917/125000)⟩⟩,
   .regular ⟨.polynomial 25,[54],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[41, 12, 13, 84, 79, 69, 56],⟨areaIndex (2,7,9),true,(116061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[40, 61, 74, 85, 9, 25, 21],⟨areaIndex (2,3,7),true,(31903/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[40, 61, 74, 86, 9, 70, 48],⟨areaIndex (3,4,7),true,(163577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[41, 62, 75, 87, 80, 24, 47],⟨areaIndex (3,7,8),true,(102571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[42, 63, 76, 88, 20, 68, 47],⟨areaIndex (4,7,8),true,(114983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[42, 3, 18, 85, 81, 60, 9],⟨areaIndex (4,5,7),true,(8523/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[42, 5, 78, 86, 23, 63, 25],⟨areaIndex (3,5,7),true,(80533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[43, 6, 79, 87, 81, 58, 17],⟨areaIndex (5,7,8),true,(30651/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[43, 55, 24, 85, 87, 64, 31],⟨areaIndex (2,8,9),true,(115843/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(115843/1000000)⟩, ⟨areaIndex (5,7,8),true,(30651/250000)⟩, ⟨areaIndex (3,5,7),true,(80533/500000)⟩,
   ⟨areaIndex (4,5,7),true,(8523/62500)⟩, ⟨areaIndex (4,7,8),true,(114983/1000000)⟩, ⟨areaIndex (3,7,8),true,(102571/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(163577/500000)⟩, ⟨areaIndex (2,3,7),true,(31903/250000)⟩, ⟨areaIndex (2,7,9),true,(116061/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(87917/125000)⟩, ⟨areaIndex (2,3,5),false,(142929/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[43, 6, 74, 21, 94, 26, 85],⟨areaIndex (0,5,7),true,(47589/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[44, 57, 74, 31, 51, 50],⟨areaIndex (0,1,8),false,(90509/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[45, 58, 75, 32, 14, 18],⟨areaIndex (0,4,8),true,(100323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[46, 59, 76, 33, 97, 29, 88],⟨areaIndex (0,5,8),true,(6221/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, false⟩,[47, 60, 77, 34, 46, 45],⟨areaIndex (1,5,8),false,(160721/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[48, 61, 78, 35, 32, 18],⟨areaIndex (4,5,8),true,(100543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[1, 7, 75, 77, 39, 72, 35],⟨areaIndex (2,3,7),true,(138709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[2, 8, 76, 78, 85, 66, 7],⟨areaIndex (2,7,9),true,(117169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[19, 10, 69, 1, 104, 26, 102],⟨areaIndex (0,1,7),true,(3809/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[47, 3, 63, 65, 31, 32, 8],⟨areaIndex (0,7,8),true,(49679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[48, 4, 64, 66, 53, 37],⟨areaIndex (1,4,8),false,(591853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[49, 5, 65, 67, 53, 52],⟨areaIndex (1,5,8),false,(95643/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(95643/125000)⟩, ⟨areaIndex (1,4,8),false,(591853/1000000)⟩, ⟨areaIndex (0,7,8),true,(49679/500000)⟩,
   ⟨areaIndex (0,1,7),true,(3809/31250)⟩, ⟨areaIndex (2,7,9),true,(117169/1000000)⟩, ⟨areaIndex (2,3,7),true,(138709/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(100543/1000000)⟩, ⟨areaIndex (1,5,8),false,(160721/200000)⟩, ⟨areaIndex (0,5,8),true,(6221/62500)⟩,
   ⟨areaIndex (0,4,8),true,(100323/1000000)⟩, ⟨areaIndex (0,1,8),false,(90509/125000)⟩, ⟨areaIndex (0,5,7),true,(47589/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[50, 6, 66, 68, 26, 78],⟨areaIndex (2,3,8),true,(28369/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[50, 65, 66, 69, 6, 76, 5],⟨areaIndex (2,7,8),true,(25591/250000)⟩⟩,
   .support 26 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [73, 24] ⟨areaIndex (2,4,9),true,(86453/500000)⟩, .regular ⟨.polynomial 27,[84, 20],⟨areaIndex (1,3,4),true,(702421/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 6, 85],⟨areaIndex (0,1,8),true,(157123/500000)⟩⟩, .regular ⟨.polynomial 29,[106, 98, 9],⟨areaIndex (0,2,9),true,(303169/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[104, 15, 74],⟨areaIndex (0,3,4),true,(286323/1000000)⟩⟩, .regular ⟨.polynomial 31,[93, 88, 23],⟨areaIndex (1,4,8),true,(300983/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[91, 89, 21],⟨areaIndex (1,5,8),true,(77151/250000)⟩⟩, .regular ⟨.polynomial 33,[8, 83, 77],⟨areaIndex (2,3,4),true,(74869/250000)⟩⟩,
   .regular ⟨.polynomial 34,[85, 83, 25],⟨areaIndex (2,4,5),true,(5037/15625)⟩⟩, .regular ⟨.polynomial 35,[84, 9, 24],⟨areaIndex (2,5,8),true,(19873/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(19873/62500)⟩, ⟨areaIndex (2,4,5),true,(5037/15625)⟩, ⟨areaIndex (2,3,4),true,(74869/250000)⟩,
   ⟨areaIndex (1,5,8),true,(77151/250000)⟩, ⟨areaIndex (1,4,8),true,(300983/1000000)⟩, ⟨areaIndex (0,3,4),true,(286323/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(303169/1000000)⟩, ⟨areaIndex (0,1,8),true,(157123/500000)⟩, ⟨areaIndex (1,3,4),true,(702421/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(86453/500000)⟩, ⟨areaIndex (2,7,8),true,(25591/250000)⟩, ⟨areaIndex (2,3,8),true,(28369/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[85, 16, 75],⟨areaIndex (2,5,9),true,(303169/1000000)⟩⟩, .regular ⟨.polynomial 1,[81, 79, 19],⟨areaIndex (3,4,5),true,(286543/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[106, 57, 104, 10, 66],⟨areaIndex (1,2,3),true,(851/8000)⟩⟩, .regular ⟨.polynomial 37,[11, 96, 57, 101, 16],⟨areaIndex (1,3,7),true,(69073/500000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 83, 12, 93, 37],⟨areaIndex (1,3,9),true,(65883/500000)⟩⟩, .regular ⟨.polynomial 5,[13, 83, 105, 85, 67],⟨areaIndex (1,3,8),true,(22261/125000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 84, 96, 86, 68],⟨areaIndex (2,3,8),true,(28481/250000)⟩⟩, .regular ⟨.polynomial 7,[97, 86, 96, 5, 40],⟨areaIndex (3,5,9),true,(197923/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[44, 6, 117, 16, 76],⟨areaIndex (1,4,5),true,(2841/25000)⟩⟩, .regular ⟨.polynomial 9,[127, 7, 118, 109, 74],⟨areaIndex (0,3,5),true,(28797/250000)⟩⟩,
   .regular ⟨.polynomial 10,[17, 90, 120, 14, 69],⟨areaIndex (0,4,8),true,(21909/200000)⟩⟩, .regular ⟨.polynomial 11,[15, 89, 14, 91, 70],⟨areaIndex (4,5,8),true,(108541/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(108541/1000000)⟩, ⟨areaIndex (0,4,8),true,(21909/200000)⟩, ⟨areaIndex (0,3,5),true,(28797/250000)⟩,
   ⟨areaIndex (1,4,5),true,(2841/25000)⟩, ⟨areaIndex (3,5,9),true,(197923/1000000)⟩, ⟨areaIndex (2,3,8),true,(28481/250000)⟩,
   ⟨areaIndex (1,3,8),true,(22261/125000)⟩, ⟨areaIndex (1,3,9),true,(65883/500000)⟩, ⟨areaIndex (1,3,7),true,(69073/500000)⟩,
   ⟨areaIndex (1,2,3),true,(851/8000)⟩, ⟨areaIndex (3,4,5),true,(286543/1000000)⟩, ⟨areaIndex (2,5,9),true,(303169/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 12,[20, 35, 10, 27, 3, 58, 78],⟨areaIndex (0,4,7),true,(115799/1000000)⟩⟩, .regular ⟨.polynomial 13,[21, 118, 92, 28, 8, 0, 77],⟨areaIndex (0,3,7),true,(128133/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 117, 13, 10, 103, 109, 49],⟨areaIndex (1,7,9),true,(96463/1000000)⟩⟩, .regular ⟨.polynomial 39,[20, 100, 45, 129, 1, 16, 50],⟨areaIndex (0,4,7),true,(137633/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[106, 92, 15, 96, 105, 4, 76],⟨areaIndex (2,4,8),true,(94549/1000000)⟩⟩, .regular ⟨.polynomial 41,[96, 17, 26, 95, 106, 5, 50],⟨areaIndex (5,8,9),true,(9959/62500)⟩⟩,
   .regular ⟨.polynomial 17,[33, 4, 14],⟨areaIndex (0,1,3),true,(388167/1000000)⟩⟩, .regular ⟨.polynomial 18,[132, 5, 36],⟨areaIndex (0,2,3),true,(179921/500000)⟩⟩,
   .regular ⟨.polynomial 19,[130, 9, 100],⟨areaIndex (0,3,4),true,(59109/200000)⟩⟩, .regular ⟨.polynomial 20,[88, 25, 101],⟨areaIndex (1,3,8),false,(250161/500000)⟩⟩,
   .regular ⟨.polynomial 21,[15, 5, 102],⟨areaIndex (2,3,4),true,(301473/1000000)⟩⟩, .regular ⟨.polynomial 22,[103, 101, 11],⟨areaIndex (3,4,5),true,(294541/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(294541/1000000)⟩, ⟨areaIndex (2,3,4),true,(301473/1000000)⟩, ⟨areaIndex (1,3,8),false,(250161/500000)⟩,
   ⟨areaIndex (0,3,4),true,(59109/200000)⟩, ⟨areaIndex (0,2,3),true,(179921/500000)⟩, ⟨areaIndex (0,1,3),true,(388167/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(9959/62500)⟩, ⟨areaIndex (2,4,8),true,(94549/1000000)⟩, ⟨areaIndex (0,4,7),true,(137633/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(96463/1000000)⟩, ⟨areaIndex (0,3,7),true,(128133/1000000)⟩, ⟨areaIndex (0,4,7),true,(115799/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [31, 37] ⟨areaIndex (0,1,4),true,(3311/25000)⟩, .regular ⟨.polynomial 42,[22],⟨areaIndex (1,2,5),true,(851/8000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,5),false,(705459/1000000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(698527/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[29],⟨areaIndex (2,3,4),false,(10588/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[103, 25, 15, 44, 35, 131, 118],⟨areaIndex (2,7,9),true,(31533/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[52, 123, 44, 45, 10, 27, 23],⟨areaIndex (2,3,7),true,(140201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[102, 16, 136, 46, 10, 39, 110],⟨areaIndex (3,4,7),true,(41169/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[103, 17, 137, 47, 142, 26, 109],⟨areaIndex (3,7,8),true,(25681/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[104, 18, 138, 48, 22, 37, 109],⟨areaIndex (4,7,8),true,(11873/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[104, 3, 20, 147, 143, 35, 10],⟨areaIndex (4,5,7),true,(36641/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[104, 5, 140, 148, 25, 125, 27],⟨areaIndex (3,5,7),true,(8329/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(8329/50000)⟩, ⟨areaIndex (4,5,7),true,(36641/250000)⟩, ⟨areaIndex (4,7,8),true,(11873/100000)⟩,
   ⟨areaIndex (3,7,8),true,(25681/250000)⟩, ⟨areaIndex (3,4,7),true,(41169/125000)⟩, ⟨areaIndex (2,3,7),true,(140201/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(31533/250000)⟩, ⟨areaIndex (2,3,4),false,(10588/15625)⟩, ⟨areaIndex (2,4,5),false,(698527/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(705459/1000000)⟩, ⟨areaIndex (1,2,5),true,(851/8000)⟩, ⟨areaIndex (0,1,4),true,(3311/25000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[105, 6, 141, 149, 56, 36, 18],⟨areaIndex (5,7,8),true,(136821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[104, 5, 135, 33, 155, 27, 146],⟨areaIndex (0,5,7),true,(95307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[105, 118, 42, 32, 112, 111],⟨areaIndex (0,1,8),false,(723609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[106, 119, 43, 33, 14, 18],⟨areaIndex (0,4,8),true,(113239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[107, 120, 44, 34, 158, 30, 149],⟨areaIndex (0,5,8),true,(100467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[108, 121, 45, 35, 32, 17],⟨areaIndex (4,5,8),true,(55473/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[54, 5, 135, 137, 39, 132, 35],⟨areaIndex (2,3,7),true,(144921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[16, 7, 128, 0, 163, 24, 161],⟨areaIndex (0,1,7),true,(131911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[106, 2, 122, 124, 30, 28, 6],⟨areaIndex (0,7,8),true,(54141/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[107, 3, 123, 125, 112, 36],⟨areaIndex (1,4,8),false,(591397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[108, 4, 124, 126, 23, 136],⟨areaIndex (2,3,8),true,(57121/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[109, 5, 125, 127, 136, 56, 46],⟨areaIndex (2,8,9),true,(13919/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(13919/100000)⟩, ⟨areaIndex (2,3,8),true,(57121/500000)⟩, ⟨areaIndex (1,4,8),false,(591397/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(54141/500000)⟩, ⟨areaIndex (0,1,7),true,(131911/1000000)⟩, ⟨areaIndex (2,3,7),true,(144921/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(55473/500000)⟩, ⟨areaIndex (0,5,8),true,(100467/1000000)⟩, ⟨areaIndex (0,4,8),true,(113239/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(723609/1000000)⟩, ⟨areaIndex (0,5,7),true,(95307/1000000)⟩, ⟨areaIndex (5,7,8),true,(136821/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[109, 124, 125, 128, 5, 135, 18],⟨areaIndex (2,7,8),true,(104397/1000000)⟩⟩, .support 26 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [48, 21] ⟨areaIndex (2,4,9),true,(188673/1000000)⟩,
   .regular ⟨.polynomial 27,[143, 17],⟨areaIndex (1,3,4),true,(351287/500000)⟩⟩, .regular ⟨.polynomial 28,[7, 6, 144],⟨areaIndex (0,1,8),true,(333193/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[165, 157, 22],⟨areaIndex (0,2,9),true,(78033/250000)⟩⟩, .regular ⟨.polynomial 30,[163, 13, 133],⟨areaIndex (0,3,4),true,(299239/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[152, 147, 20],⟨areaIndex (1,4,8),true,(30473/100000)⟩⟩, .regular ⟨.polynomial 32,[150, 148, 18],⟨areaIndex (1,5,8),true,(322821/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 39, 136],⟨areaIndex (2,3,4),true,(301791/1000000)⟩⟩, .regular ⟨.polynomial 34,[144, 142, 22],⟨areaIndex (2,4,5),true,(83141/250000)⟩⟩,
   .regular ⟨.polynomial 35,[143, 9, 21],⟨areaIndex (2,5,8),true,(167109/500000)⟩⟩, .regular ⟨.polynomial 36,[144, 29, 134],⟨areaIndex (2,5,9),true,(78033/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(78033/250000)⟩, ⟨areaIndex (2,5,8),true,(167109/500000)⟩, ⟨areaIndex (2,4,5),true,(83141/250000)⟩,
   ⟨areaIndex (2,3,4),true,(301791/1000000)⟩, ⟨areaIndex (1,5,8),true,(322821/1000000)⟩, ⟨areaIndex (1,4,8),true,(30473/100000)⟩,
   ⟨areaIndex (0,3,4),true,(299239/1000000)⟩, ⟨areaIndex (0,2,9),true,(78033/250000)⟩, ⟨areaIndex (0,1,8),true,(333193/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(351287/500000)⟩, ⟨areaIndex (2,4,9),true,(188673/1000000)⟩, ⟨areaIndex (2,7,8),true,(104397/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 1,[140, 138, 18],⟨areaIndex (3,4,5),true,(148473/500000)⟩⟩, .regular ⟨.polynomial 2,[165, 56, 163, 10, 125],⟨areaIndex (1,2,3),true,(114169/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 155, 56, 160, 16],⟨areaIndex (1,3,7),true,(17311/125000)⟩⟩, .regular ⟨.polynomial 4,[1, 142, 12, 152, 34],⟨areaIndex (1,3,9),true,(143429/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[13, 142, 164, 144, 126],⟨areaIndex (1,3,8),true,(2783/15625)⟩⟩, .regular ⟨.polynomial 6,[8, 143, 155, 145, 127],⟨areaIndex (2,3,8),true,(114293/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[156, 145, 155, 5, 37],⟨areaIndex (3,5,9),true,(106009/500000)⟩⟩, .regular ⟨.polynomial 8,[42, 6, 176, 16, 135],⟨areaIndex (1,4,5),true,(24661/200000)⟩⟩,
   .regular ⟨.polynomial 9,[186, 7, 177, 168, 133],⟨areaIndex (0,3,5),true,(58447/500000)⟩⟩, .regular ⟨.polynomial 10,[17, 149, 179, 14, 47],⟨areaIndex (0,4,8),true,(118577/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[15, 148, 14, 150, 48],⟨areaIndex (4,5,8),true,(116649/1000000)⟩⟩, .regular ⟨.polynomial 13,[20, 176, 150, 27, 7, 55, 135],⟨areaIndex (0,3,7),true,(4259/31250)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(4259/31250)⟩, ⟨areaIndex (4,5,8),true,(116649/1000000)⟩, ⟨areaIndex (0,4,8),true,(118577/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(58447/500000)⟩, ⟨areaIndex (1,4,5),true,(24661/200000)⟩, ⟨areaIndex (3,5,9),true,(106009/500000)⟩,
   ⟨areaIndex (2,3,8),true,(114293/1000000)⟩, ⟨areaIndex (1,3,8),true,(2783/15625)⟩, ⟨areaIndex (1,3,9),true,(143429/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(17311/125000)⟩, ⟨areaIndex (1,2,3),true,(114169/1000000)⟩, ⟨areaIndex (3,4,5),true,(148473/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 38,[5, 175, 12, 9, 161, 167, 45],⟨areaIndex (1,7,9),true,(25371/250000)⟩⟩, .regular ⟨.polynomial 39,[19, 158, 41, 187, 1, 15, 46],⟨areaIndex (0,4,7),true,(73557/500000)⟩⟩,
   .regular ⟨.polynomial 43,[23, 14, 153, 48, 10, 16, 47],⟨areaIndex (1,4,9),true,(21027/50000)⟩⟩, .regular ⟨.polynomial 44,[8, 162, 15, 43, 164, 40, 48],⟨areaIndex (4,7,9),true,(96497/500000)⟩⟩,
   .regular ⟨.polynomial 40,[166, 152, 16, 156, 165, 5, 136],⟨areaIndex (2,4,8),true,(193/2000)⟩⟩, .regular ⟨.polynomial 41,[156, 18, 27, 155, 166, 6, 48],⟨areaIndex (5,8,9),true,(17951/100000)⟩⟩,
   .regular ⟨.polynomial 17,[34, 6, 15],⟨areaIndex (0,1,3),true,(406687/1000000)⟩⟩, .regular ⟨.polynomial 18,[192, 7, 36],⟨areaIndex (0,2,3),true,(374209/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[190, 10, 160],⟨areaIndex (0,3,4),true,(304577/1000000)⟩⟩, .regular ⟨.polynomial 20,[148, 26, 161],⟨areaIndex (1,3,8),false,(19863/40000)⟩⟩,
   .regular ⟨.polynomial 45,[177, 9, 157],⟨areaIndex (1,5,9),true,(71871/250000)⟩⟩, .regular ⟨.polynomial 21,[17, 6, 163],⟨areaIndex (2,3,4),true,(303793/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(303793/1000000)⟩, ⟨areaIndex (1,5,9),true,(71871/250000)⟩, ⟨areaIndex (1,3,8),false,(19863/40000)⟩,
   ⟨areaIndex (0,3,4),true,(304577/1000000)⟩, ⟨areaIndex (0,2,3),true,(374209/1000000)⟩, ⟨areaIndex (0,1,3),true,(406687/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(17951/100000)⟩, ⟨areaIndex (2,4,8),true,(193/2000)⟩, ⟨areaIndex (4,7,9),true,(96497/500000)⟩,
   ⟨areaIndex (1,4,9),true,(21027/50000)⟩, ⟨areaIndex (0,4,7),true,(73557/500000)⟩, ⟨areaIndex (1,7,9),true,(25371/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 22,[164, 162, 13],⟨areaIndex (3,4,5),true,(302649/1000000)⟩⟩, .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [33, 39] ⟨areaIndex (0,1,4),true,(140573/1000000)⟩,
   .regular ⟨.polynomial 42,[24],⟨areaIndex (1,2,5),true,(114169/1000000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,5),false,(697351/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(696207/1000000)⟩⟩, .regular ⟨.polynomial 25,[31],⟨areaIndex (2,3,4),false,(166859/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[51, 183, 45, 46, 10, 28, 24],⟨areaIndex (2,3,7),true,(36903/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[52, 184, 46, 47, 38, 193, 43],⟨areaIndex (2,7,9),true,(129583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[163, 19, 197, 48, 11, 41, 171],⟨areaIndex (3,4,7),true,(330597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[164, 20, 198, 49, 203, 28, 170],⟨areaIndex (3,7,8),true,(102727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[165, 21, 199, 50, 24, 39, 170],⟨areaIndex (4,7,8),true,(120387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[165, 4, 23, 208, 204, 37, 10],⟨areaIndex (4,5,7),true,(151031/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(151031/1000000)⟩, ⟨areaIndex (4,7,8),true,(120387/1000000)⟩, ⟨areaIndex (3,7,8),true,(102727/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(330597/1000000)⟩, ⟨areaIndex (2,7,9),true,(129583/1000000)⟩, ⟨areaIndex (2,3,7),true,(36903/250000)⟩,
   ⟨areaIndex (2,3,4),false,(166859/250000)⟩, ⟨areaIndex (2,4,5),false,(696207/1000000)⟩, ⟨areaIndex (2,3,5),false,(697351/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(114169/1000000)⟩, ⟨areaIndex (0,1,4),true,(140573/1000000)⟩, ⟨areaIndex (3,4,5),true,(302649/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[165, 4, 201, 209, 27, 186, 29],⟨areaIndex (3,5,7),true,(84859/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[166, 5, 202, 210, 56, 38, 19],⟨areaIndex (5,7,8),true,(142383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[165, 5, 196, 35, 216, 29, 207],⟨areaIndex (0,5,7),true,(23871/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[166, 179, 44, 34, 173, 172],⟨areaIndex (0,1,8),false,(1809/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[167, 180, 45, 35, 218, 31, 209],⟨areaIndex (0,5,8),true,(101141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[113, 3, 194, 196, 39, 191, 35],⟨areaIndex (2,3,7),true,(75433/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 5, 187, 0, 222, 23, 220],⟨areaIndex (0,1,7),true,(134833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 7, 188, 190, 192, 182, 36],⟨areaIndex (3,7,9),true,(8359/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[166, 33, 182, 184, 32, 30, 5],⟨areaIndex (0,7,8),true,(22371/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[167, 34, 183, 185, 172, 37],⟨areaIndex (1,4,8),false,(294929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[168, 35, 184, 186, 42, 31, 23],⟨areaIndex (1,8,9),true,(105247/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[169, 36, 185, 187, 23, 197],⟨areaIndex (2,3,8),true,(28653/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(28653/250000)⟩, ⟨areaIndex (1,8,9),true,(105247/500000)⟩, ⟨areaIndex (1,4,8),false,(294929/500000)⟩,
   ⟨areaIndex (0,7,8),true,(22371/200000)⟩, ⟨areaIndex (3,7,9),true,(8359/62500)⟩, ⟨areaIndex (0,1,7),true,(134833/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(75433/500000)⟩, ⟨areaIndex (0,5,8),true,(101141/1000000)⟩, ⟨areaIndex (0,1,8),false,(1809/2500)⟩,
   ⟨areaIndex (0,5,7),true,(23871/250000)⟩, ⟨areaIndex (5,7,8),true,(142383/1000000)⟩, ⟨areaIndex (3,5,7),true,(84859/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[170, 37, 186, 188, 20, 19],⟨areaIndex (2,5,8),false,(4689/8000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[171, 38, 187, 189, 198, 59, 49],⟨areaIndex (2,8,9),true,(17891/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[172, 39, 188, 190, 6, 34, 185],⟨areaIndex (7,8,9),true,(5853/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[172, 187, 188, 191, 9, 198, 19],⟨areaIndex (2,7,8),true,(13207/125000)⟩⟩,
   .support 26 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [52, 23] ⟨areaIndex (2,4,9),true,(97321/500000)⟩, .regular ⟨.polynomial 27,[206, 19],⟨areaIndex (1,3,4),true,(702577/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 9, 207],⟨areaIndex (0,1,8),true,(42461/125000)⟩⟩, .regular ⟨.polynomial 29,[228, 220, 23],⟨areaIndex (0,2,9),true,(315583/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[214, 209, 21],⟨areaIndex (1,4,8),true,(306387/1000000)⟩⟩, .regular ⟨.polynomial 32,[212, 210, 19],⟨areaIndex (1,5,8),true,(328383/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 41, 198],⟨areaIndex (2,3,4),true,(19007/62500)⟩⟩, .regular ⟨.polynomial 34,[206, 204, 23],⟨areaIndex (2,4,5),true,(337031/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(337031/1000000)⟩, ⟨areaIndex (2,3,4),true,(19007/62500)⟩, ⟨areaIndex (1,5,8),true,(328383/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(306387/1000000)⟩, ⟨areaIndex (0,2,9),true,(315583/1000000)⟩, ⟨areaIndex (0,1,8),true,(42461/125000)⟩,
   ⟨areaIndex (1,3,4),true,(702577/1000000)⟩, ⟨areaIndex (2,4,9),true,(97321/500000)⟩, ⟨areaIndex (2,7,8),true,(13207/125000)⟩,
   ⟨areaIndex (7,8,9),true,(5853/50000)⟩, ⟨areaIndex (2,8,9),true,(17891/125000)⟩, ⟨areaIndex (2,5,8),false,(4689/8000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 35,[205, 8, 22],⟨areaIndex (2,5,8),true,(341039/1000000)⟩⟩, .regular ⟨.polynomial 36,[206, 29, 196],⟨areaIndex (2,5,9),true,(315583/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[226, 58, 224, 8, 186],⟨areaIndex (1,2,3),true,(7363/62500)⟩⟩, .regular ⟨.polynomial 37,[9, 216, 58, 221, 17],⟨areaIndex (1,3,7),true,(138853/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 203, 10, 213, 34],⟨areaIndex (1,3,9),true,(73571/500000)⟩⟩, .regular ⟨.polynomial 5,[11, 203, 225, 205, 187],⟨areaIndex (1,3,8),true,(178113/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[7, 204, 216, 206, 188],⟨areaIndex (2,3,8),true,(57331/500000)⟩⟩, .regular ⟨.polynomial 7,[217, 206, 216, 42, 37],⟨areaIndex (3,5,9),true,(216051/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 43, 237, 14, 196],⟨areaIndex (1,4,5),true,(25419/200000)⟩⟩, .regular ⟨.polynomial 9,[247, 44, 238, 229, 194],⟨areaIndex (0,3,5),true,(117829/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 210, 240, 13, 48],⟨areaIndex (0,4,8),true,(60499/500000)⟩⟩, .regular ⟨.polynomial 11,[14, 209, 13, 211, 49],⟨areaIndex (4,5,8),true,(118881/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(118881/1000000)⟩, ⟨areaIndex (0,4,8),true,(60499/500000)⟩, ⟨areaIndex (0,3,5),true,(117829/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(25419/200000)⟩, ⟨areaIndex (3,5,9),true,(216051/1000000)⟩, ⟨areaIndex (2,3,8),true,(57331/500000)⟩,
   ⟨areaIndex (1,3,8),true,(178113/1000000)⟩, ⟨areaIndex (1,3,9),true,(73571/500000)⟩, ⟨areaIndex (1,3,7),true,(138853/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(7363/62500)⟩, ⟨areaIndex (2,5,9),true,(315583/1000000)⟩, ⟨areaIndex (2,5,8),true,(341039/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 13,[18, 237, 211, 29, 7, 58, 196],⟨areaIndex (0,3,7),true,(139331/1000000)⟩⟩, .regular ⟨.polynomial 39,[52, 218, 40, 247, 0, 13, 45],⟨areaIndex (0,4,7),true,(76023/500000)⟩⟩,
   .regular ⟨.polynomial 43,[20, 12, 213, 47, 9, 14, 46],⟨areaIndex (1,4,9),true,(434739/1000000)⟩⟩, .regular ⟨.polynomial 46,[228, 13, 24, 48, 28, 220, 26],⟨areaIndex (1,7,9),true,(106273/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 223, 14, 43, 225, 40, 48],⟨areaIndex (4,7,9),true,(49641/250000)⟩⟩, .regular ⟨.polynomial 40,[227, 213, 15, 217, 226, 5, 197],⟨areaIndex (2,4,8),true,(97149/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[217, 17, 25, 216, 227, 6, 48],⟨areaIndex (5,8,9),true,(93123/500000)⟩⟩, .regular ⟨.polynomial 17,[36, 6, 15],⟨areaIndex (0,1,3),true,(413017/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[250, 9, 220],⟨areaIndex (0,3,4),true,(153499/500000)⟩⟩, .regular ⟨.polynomial 20,[208, 24, 221],⟨areaIndex (1,3,8),false,(247459/500000)⟩⟩,
   .regular ⟨.polynomial 45,[237, 6, 217],⟨areaIndex (1,5,9),true,(292273/1000000)⟩⟩, .regular ⟨.polynomial 21,[16, 5, 223],⟨areaIndex (2,3,4),true,(304811/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(304811/1000000)⟩, ⟨areaIndex (1,5,9),true,(292273/1000000)⟩, ⟨areaIndex (1,3,8),false,(247459/500000)⟩,
   ⟨areaIndex (0,3,4),true,(153499/500000)⟩, ⟨areaIndex (0,1,3),true,(413017/1000000)⟩, ⟨areaIndex (5,8,9),true,(93123/500000)⟩,
   ⟨areaIndex (2,4,8),true,(97149/1000000)⟩, ⟨areaIndex (4,7,9),true,(49641/250000)⟩, ⟨areaIndex (1,7,9),true,(106273/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(434739/1000000)⟩, ⟨areaIndex (0,4,7),true,(76023/500000)⟩, ⟨areaIndex (0,3,7),true,(139331/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 22,[224, 222, 12],⟨areaIndex (3,4,5),true,(304881/1000000)⟩⟩, .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [30, 39] ⟨areaIndex (0,1,4),true,(5753/40000)⟩,
   .regular ⟨.polynomial 42,[23],⟨areaIndex (1,2,5),true,(7363/62500)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,5),false,(695119/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(695189/1000000)⟩⟩, .regular ⟨.polynomial 25,[29],⟨areaIndex (2,3,4),false,(662969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[50, 243, 45, 47, 34, 252, 40],⟨areaIndex (2,7,9),true,(130947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[222, 15, 256, 48, 10, 37, 230],⟨areaIndex (3,4,7),true,(66213/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[223, 16, 257, 49, 21, 35, 228],⟨areaIndex (4,7,8),true,(121043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[223, 51, 20, 266, 262, 33, 8],⟨areaIndex (4,5,7),true,(76383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[223, 3, 259, 267, 24, 244, 26],⟨areaIndex (3,5,7),true,(170943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[224, 4, 260, 268, 54, 34, 16],⟨areaIndex (5,7,8),true,(144693/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(144693/1000000)⟩, ⟨areaIndex (3,5,7),true,(170943/1000000)⟩, ⟨areaIndex (4,5,7),true,(76383/500000)⟩,
   ⟨areaIndex (4,7,8),true,(121043/1000000)⟩, ⟨areaIndex (3,4,7),true,(66213/200000)⟩, ⟨areaIndex (2,7,9),true,(130947/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(662969/1000000)⟩, ⟨areaIndex (2,4,5),false,(695189/1000000)⟩, ⟨areaIndex (2,3,5),false,(695119/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(7363/62500)⟩, ⟨areaIndex (0,1,4),true,(5753/40000)⟩, ⟨areaIndex (3,4,5),true,(304881/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[223, 4, 254, 32, 274, 26, 265],⟨areaIndex (0,5,7),true,(47791/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[224, 237, 40, 31, 275, 27, 266],⟨areaIndex (0,5,8),true,(50753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[52, 5, 251, 256, 44, 32],⟨areaIndex (1,3,7),true,(69427/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[171, 3, 252, 254, 36, 249, 32],⟨areaIndex (2,3,7),true,(151879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 5, 245, 0, 280, 20, 278],⟨areaIndex (0,1,7),true,(27163/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[12, 7, 246, 248, 250, 240, 33],⟨areaIndex (3,7,9),true,(134343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[224, 30, 240, 242, 29, 28, 5],⟨areaIndex (0,7,8),true,(56739/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[225, 31, 241, 243, 230, 34],⟨areaIndex (1,4,8),false,(294627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[226, 32, 242, 244, 39, 29, 21],⟨areaIndex (1,8,9),true,(13503/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[227, 33, 243, 245, 21, 255],⟨areaIndex (2,3,8),true,(57387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[228, 34, 244, 246, 18, 17],⟨areaIndex (2,5,8),false,(23379/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[229, 35, 245, 247, 256, 54, 45],⟨areaIndex (2,8,9),true,(36157/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(36157/250000)⟩, ⟨areaIndex (2,5,8),false,(23379/40000)⟩, ⟨areaIndex (2,3,8),true,(57387/500000)⟩,
   ⟨areaIndex (1,8,9),true,(13503/62500)⟩, ⟨areaIndex (1,4,8),false,(294627/500000)⟩, ⟨areaIndex (0,7,8),true,(56739/500000)⟩,
   ⟨areaIndex (3,7,9),true,(134343/1000000)⟩, ⟨areaIndex (0,1,7),true,(27163/200000)⟩, ⟨areaIndex (2,3,7),true,(151879/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(69427/500000)⟩, ⟨areaIndex (0,5,8),true,(50753/500000)⟩, ⟨areaIndex (0,5,7),true,(47791/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[230, 36, 246, 248, 6, 31, 243],⟨areaIndex (7,8,9),true,(4729/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[230, 245, 246, 249, 9, 256, 18],⟨areaIndex (2,7,8),true,(4239/40000)⟩⟩,
   .support 26 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [48, 21] ⟨areaIndex (2,4,9),true,(24621/125000)⟩, .regular ⟨.polynomial 47,[10, 38, 12],⟨areaIndex (0,1,3),true,(207/500)⟩⟩,
   .regular ⟨.polynomial 28,[11, 9, 265],⟨areaIndex (0,1,8),true,(342293/1000000)⟩⟩, .regular ⟨.polynomial 29,[286, 278, 22],⟨areaIndex (0,2,9),true,(316947/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[272, 267, 21],⟨areaIndex (1,4,8),true,(307043/1000000)⟩⟩, .regular ⟨.polynomial 32,[270, 268, 19],⟨areaIndex (1,5,8),true,(330693/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 38, 256],⟨areaIndex (2,3,4),true,(304923/1000000)⟩⟩, .regular ⟨.polynomial 34,[264, 262, 23],⟨areaIndex (2,4,5),true,(169383/500000)⟩⟩,
   .regular ⟨.polynomial 35,[263, 8, 22],⟨areaIndex (2,5,8),true,(85917/250000)⟩⟩, .regular ⟨.polynomial 36,[264, 28, 254],⟨areaIndex (2,5,9),true,(316947/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(316947/1000000)⟩, ⟨areaIndex (2,5,8),true,(85917/250000)⟩, ⟨areaIndex (2,4,5),true,(169383/500000)⟩,
   ⟨areaIndex (2,3,4),true,(304923/1000000)⟩, ⟨areaIndex (1,5,8),true,(330693/1000000)⟩, ⟨areaIndex (1,4,8),true,(307043/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(316947/1000000)⟩, ⟨areaIndex (0,1,8),true,(342293/1000000)⟩, ⟨areaIndex (0,1,3),true,(207/500)⟩,
   ⟨areaIndex (2,4,9),true,(24621/125000)⟩, ⟨areaIndex (2,7,8),true,(4239/40000)⟩, ⟨areaIndex (7,8,9),true,(4729/40000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 48,[8, 289, 298, 39, 253],⟨areaIndex (0,3,5),true,(5911/50000)⟩⟩, .regular ⟨.polynomial 2,[285, 56, 283, 67, 245],⟨areaIndex (1,2,3),true,(59483/500000)⟩⟩,
   .regular ⟨.polynomial 37,[68, 275, 56, 280, 18],⟨areaIndex (1,3,7),true,(34749/250000)⟩⟩, .regular ⟨.polynomial 4,[1, 262, 69, 272, 33],⟨areaIndex (1,3,9),true,(148621/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[7, 262, 274, 264, 246],⟨areaIndex (2,3,8),true,(14349/125000)⟩⟩, .regular ⟨.polynomial 7,[275, 264, 274, 40, 35],⟨areaIndex (3,5,9),true,(10891/50000)⟩⟩,
   .regular ⟨.polynomial 8,[40, 41, 295, 72, 254],⟨areaIndex (1,4,5),true,(128633/1000000)⟩⟩, .regular ⟨.polynomial 10,[14, 267, 297, 12, 45],⟨areaIndex (0,4,8),true,(3813/31250)⟩⟩,
   .regular ⟨.polynomial 11,[13, 266, 12, 268, 46],⟨areaIndex (4,5,8),true,(29959/250000)⟩⟩, .regular ⟨.polynomial 13,[75, 294, 268, 28, 5, 55, 253],⟨areaIndex (0,3,7),true,(1407/10000)⟩⟩,
   .regular ⟨.polynomial 39,[49, 275, 38, 304, 0, 12, 42],⟨areaIndex (0,4,7),true,(9621/62500)⟩⟩, .regular ⟨.polynomial 43,[77, 11, 270, 44, 7, 13, 43],⟨areaIndex (1,4,9),true,(220031/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(220031/500000)⟩, ⟨areaIndex (0,4,7),true,(9621/62500)⟩, ⟨areaIndex (0,3,7),true,(1407/10000)⟩,
   ⟨areaIndex (4,5,8),true,(29959/250000)⟩, ⟨areaIndex (0,4,8),true,(3813/31250)⟩, ⟨areaIndex (1,4,5),true,(128633/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(10891/50000)⟩, ⟨areaIndex (2,3,8),true,(14349/125000)⟩, ⟨areaIndex (1,3,9),true,(148621/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(34749/250000)⟩, ⟨areaIndex (1,2,3),true,(59483/500000)⟩, ⟨areaIndex (0,3,5),true,(5911/50000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 46,[285, 12, 23, 45, 27, 277, 25],⟨areaIndex (1,7,9),true,(54319/500000)⟩⟩, .regular ⟨.polynomial 44,[7, 280, 13, 41, 282, 39, 45],⟨areaIndex (4,7,9),true,(200533/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[284, 270, 14, 274, 283, 5, 254],⟨areaIndex (2,4,8),true,(48707/500000)⟩⟩, .regular ⟨.polynomial 41,[274, 16, 24, 273, 284, 6, 45],⟨areaIndex (5,8,9),true,(189067/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[35, 6, 13],⟨areaIndex (0,1,3),true,(415511/1000000)⟩⟩, .regular ⟨.polynomial 19,[307, 9, 277],⟨areaIndex (0,3,4),true,(19251/62500)⟩⟩,
   .regular ⟨.polynomial 20,[265, 23, 278],⟨areaIndex (1,3,8),false,(247131/500000)⟩⟩, .regular ⟨.polynomial 45,[294, 6, 274],⟨areaIndex (1,5,9),true,(147319/500000)⟩⟩,
   .regular ⟨.polynomial 21,[15, 5, 280],⟨areaIndex (2,3,4),true,(152603/500000)⟩⟩, .regular ⟨.polynomial 22,[281, 279, 12],⟨areaIndex (3,4,5),true,(76459/250000)⟩⟩,
   .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [29, 38] ⟨areaIndex (0,1,4),true,(14513/100000)⟩, .regular ⟨.polynomial 42,[21],⟨areaIndex (1,2,5),true,(59483/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(59483/500000)⟩, ⟨areaIndex (0,1,4),true,(14513/100000)⟩, ⟨areaIndex (3,4,5),true,(76459/250000)⟩,
   ⟨areaIndex (2,3,4),true,(152603/500000)⟩, ⟨areaIndex (1,5,9),true,(147319/500000)⟩, ⟨areaIndex (1,3,8),false,(247131/500000)⟩,
   ⟨areaIndex (0,3,4),true,(19251/62500)⟩, ⟨areaIndex (0,1,3),true,(415511/1000000)⟩, ⟨areaIndex (5,8,9),true,(189067/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(48707/500000)⟩, ⟨areaIndex (4,7,9),true,(200533/1000000)⟩, ⟨areaIndex (1,7,9),true,(54319/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,5),false,(173541/250000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(347397/500000)⟩⟩,
   .regular ⟨.polynomial 25,[28],⟨areaIndex (2,3,4),false,(330617/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[107, 300, 44, 46, 33, 309, 39],⟨areaIndex (2,7,9),true,(8217/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[279, 15, 313, 47, 10, 94, 287],⟨areaIndex (3,4,7),true,(165641/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[280, 16, 314, 48, 21, 34, 285],⟨areaIndex (4,7,8),true,(24267/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[280, 50, 20, 323, 319, 32, 8],⟨areaIndex (4,5,7),true,(38377/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[280, 3, 316, 324, 30, 301, 25],⟨areaIndex (3,5,7),true,(85733/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[281, 4, 317, 325, 54, 33, 16],⟨areaIndex (5,7,8),true,(14569/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[280, 4, 311, 30, 331, 32, 322],⟨areaIndex (0,5,7),true,(47811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[281, 294, 39, 88, 332, 33, 323],⟨areaIndex (0,5,8),true,(50829/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[227, 2, 308, 310, 33, 305, 30],⟨areaIndex (2,3,7),true,(152193/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(152193/1000000)⟩, ⟨areaIndex (0,5,8),true,(50829/500000)⟩, ⟨areaIndex (0,5,7),true,(47811/500000)⟩,
   ⟨areaIndex (5,7,8),true,(14569/100000)⟩, ⟨areaIndex (3,5,7),true,(85733/500000)⟩, ⟨areaIndex (4,5,7),true,(38377/250000)⟩,
   ⟨areaIndex (4,7,8),true,(24267/200000)⟩, ⟨areaIndex (3,4,7),true,(165641/500000)⟩, ⟨areaIndex (2,7,9),true,(8217/62500)⟩,
   ⟨areaIndex (2,3,4),false,(330617/500000)⟩, ⟨areaIndex (2,4,5),false,(347397/500000)⟩, ⟨areaIndex (2,3,5),false,(173541/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 4, 301, 0, 336, 19, 334],⟨areaIndex (0,1,7),true,(8513/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 6, 302, 304, 306, 296, 31],⟨areaIndex (3,7,9),true,(33651/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[280, 29, 296, 298, 28, 27, 4],⟨areaIndex (0,7,8),true,(114157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[281, 30, 297, 299, 286, 32],⟨areaIndex (1,4,8),false,(589009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[282, 31, 298, 300, 36, 28, 20],⟨areaIndex (1,8,9),true,(5457/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[283, 32, 299, 301, 20, 311],⟨areaIndex (2,3,8),true,(114837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[284, 33, 300, 302, 17, 16],⟨areaIndex (2,5,8),false,(146007/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[285, 34, 301, 303, 312, 52, 43],⟨areaIndex (2,8,9),true,(2269/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[286, 35, 302, 304, 6, 30, 299],⟨areaIndex (7,8,9),true,(118659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[286, 301, 302, 305, 9, 312, 17],⟨areaIndex (2,7,8),true,(106087/1000000)⟩⟩,
   .support 26 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [46, 20] ⟨areaIndex (2,4,9),true,(197887/1000000)⟩, .regular ⟨.polynomial 47,[10, 37, 44],⟨areaIndex (0,1,3),true,(12997/31250)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(12997/31250)⟩, ⟨areaIndex (2,4,9),true,(197887/1000000)⟩, ⟨areaIndex (2,7,8),true,(106087/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(118659/1000000)⟩, ⟨areaIndex (2,8,9),true,(2269/15625)⟩, ⟨areaIndex (2,5,8),false,(146007/250000)⟩,
   ⟨areaIndex (2,3,8),true,(114837/1000000)⟩, ⟨areaIndex (1,8,9),true,(5457/25000)⟩, ⟨areaIndex (1,4,8),false,(589009/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(114157/1000000)⟩, ⟨areaIndex (3,7,9),true,(33651/250000)⟩, ⟨areaIndex (0,1,7),true,(8513/62500)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 28,[11, 9, 321],⟨areaIndex (0,1,8),true,(68673/200000)⟩⟩, .regular ⟨.polynomial 29,[342, 334, 21],⟨areaIndex (0,2,9),true,(9921/31250)⟩⟩,
   .regular ⟨.polynomial 31,[328, 323, 20],⟨areaIndex (1,4,8),true,(61467/200000)⟩⟩, .regular ⟨.polynomial 32,[326, 324, 18],⟨areaIndex (1,5,8),true,(33169/100000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 37, 312],⟨areaIndex (2,3,4),true,(305251/1000000)⟩⟩, .regular ⟨.polynomial 49,[17, 318, 21],⟨areaIndex (2,3,5),true,(416659/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[321, 319, 23],⟨areaIndex (2,4,5),true,(84877/250000)⟩⟩, .regular ⟨.polynomial 35,[320, 9, 22],⟨areaIndex (2,5,8),true,(344777/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[321, 28, 311],⟨areaIndex (2,5,9),true,(9921/31250)⟩⟩, .regular ⟨.polynomial 48,[9, 346, 355, 39, 310],⟨areaIndex (0,3,5),true,(118699/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[342, 54, 340, 124, 302],⟨areaIndex (1,2,3),true,(119427/1000000)⟩⟩, .regular ⟨.polynomial 37,[125, 332, 113, 337, 19],⟨areaIndex (1,3,7),true,(69527/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(69527/500000)⟩, ⟨areaIndex (1,2,3),true,(119427/1000000)⟩, ⟨areaIndex (0,3,5),true,(118699/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(9921/31250)⟩, ⟨areaIndex (2,5,8),true,(344777/1000000)⟩, ⟨areaIndex (2,4,5),true,(84877/250000)⟩,
   ⟨areaIndex (2,3,5),true,(416659/1000000)⟩, ⟨areaIndex (2,3,4),true,(305251/1000000)⟩, ⟨areaIndex (1,5,8),true,(33169/100000)⟩,
   ⟨areaIndex (1,4,8),true,(61467/200000)⟩, ⟨areaIndex (0,2,9),true,(9921/31250)⟩, ⟨areaIndex (0,1,8),true,(68673/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 4,[1, 319, 126, 329, 33],⟨areaIndex (1,3,9),true,(29841/200000)⟩⟩, .regular ⟨.polynomial 6,[8, 319, 7, 321, 303],⟨areaIndex (2,3,8),true,(57477/500000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 321, 331, 40, 35],⟨areaIndex (3,5,9),true,(218819/1000000)⟩⟩, .regular ⟨.polynomial 8,[40, 41, 352, 129, 311],⟨areaIndex (1,4,5),true,(25853/200000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 324, 354, 13, 45],⟨areaIndex (0,4,8),true,(24487/200000)⟩⟩, .regular ⟨.polynomial 11,[14, 323, 13, 325, 46],⟨areaIndex (4,5,8),true,(60119/500000)⟩⟩,
   .regular ⟨.polynomial 13,[132, 351, 325, 29, 5, 55, 310],⟨areaIndex (0,3,7),true,(141237/1000000)⟩⟩, .regular ⟨.polynomial 39,[49, 332, 38, 361, 0, 12, 42],⟨areaIndex (0,4,7),true,(77363/500000)⟩⟩,
   .regular ⟨.polynomial 43,[134, 11, 327, 44, 7, 13, 43],⟨areaIndex (1,4,9),true,(442109/1000000)⟩⟩, .regular ⟨.polynomial 46,[342, 12, 24, 45, 28, 334, 26],⟨areaIndex (1,7,9),true,(109483/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[7, 337, 13, 41, 339, 39, 45],⟨areaIndex (4,7,9),true,(12587/62500)⟩⟩, .regular ⟨.polynomial 40,[17, 327, 14, 331, 340, 5, 311],⟨areaIndex (2,4,8),true,(97599/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(97599/1000000)⟩, ⟨areaIndex (4,7,9),true,(12587/62500)⟩, ⟨areaIndex (1,7,9),true,(109483/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(442109/1000000)⟩, ⟨areaIndex (0,4,7),true,(77363/500000)⟩, ⟨areaIndex (0,3,7),true,(141237/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(60119/500000)⟩, ⟨areaIndex (0,4,8),true,(24487/200000)⟩, ⟨areaIndex (1,4,5),true,(25853/200000)⟩,
   ⟨areaIndex (3,5,9),true,(218819/1000000)⟩, ⟨areaIndex (2,3,8),true,(57477/500000)⟩, ⟨areaIndex (1,3,9),true,(29841/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 41,[331, 16, 25, 330, 341, 6, 45],⟨areaIndex (5,8,9),true,(190217/1000000)⟩⟩, .regular ⟨.polynomial 17,[36, 6, 13],⟨areaIndex (0,1,3),true,(416499/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[364, 9, 334],⟨areaIndex (0,3,4),true,(61687/200000)⟩⟩, .regular ⟨.polynomial 20,[322, 24, 335],⟨areaIndex (1,3,8),false,(49397/100000)⟩⟩,
   .regular ⟨.polynomial 45,[351, 6, 331],⟨areaIndex (1,5,9),true,(295483/1000000)⟩⟩, .regular ⟨.polynomial 21,[15, 5, 337],⟨areaIndex (2,3,4),true,(305553/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[338, 336, 12],⟨areaIndex (3,4,5),true,(153119/500000)⟩⟩, .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [30, 39] ⟨areaIndex (0,1,4),true,(72833/500000)⟩,
   .regular ⟨.polynomial 42,[21],⟨areaIndex (1,2,5),true,(119427/1000000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,5),false,(346881/500000)⟩⟩,
   .regular ⟨.polynomial 24,[28],⟨areaIndex (3,4,5),false,(583341/1000000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,4,5),false,(694447/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(694447/1000000)⟩, ⟨areaIndex (3,4,5),false,(583341/1000000)⟩, ⟨areaIndex (2,3,5),false,(346881/500000)⟩,
   ⟨areaIndex (1,2,5),true,(119427/1000000)⟩, ⟨areaIndex (0,1,4),true,(72833/500000)⟩, ⟨areaIndex (3,4,5),true,(153119/500000)⟩,
   ⟨areaIndex (2,3,4),true,(305553/1000000)⟩, ⟨areaIndex (1,5,9),true,(295483/1000000)⟩, ⟨areaIndex (1,3,8),false,(49397/100000)⟩,
   ⟨areaIndex (0,3,4),true,(61687/200000)⟩, ⟨areaIndex (0,1,3),true,(416499/1000000)⟩, ⟨areaIndex (5,8,9),true,(190217/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 25,[29],⟨areaIndex (2,3,4),false,(165123/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[165, 358, 46, 48, 35, 367, 41],⟨areaIndex (2,7,9),true,(131679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[337, 16, 371, 49, 11, 152, 345],⟨areaIndex (3,4,7),true,(41421/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[338, 17, 372, 50, 22, 36, 343],⟨areaIndex (4,7,8),true,(24291/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[338, 52, 21, 381, 377, 33, 9],⟨areaIndex (4,5,7),true,(153813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[338, 3, 374, 382, 31, 35, 26],⟨areaIndex (3,5,7),true,(43011/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[339, 4, 375, 383, 55, 34, 17],⟨areaIndex (5,7,8),true,(18263/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[338, 4, 369, 31, 389, 33, 380],⟨areaIndex (0,5,7),true,(11959/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[339, 352, 41, 146, 390, 34, 381],⟨areaIndex (0,5,8),true,(101831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[285, 2, 366, 368, 34, 39, 31],⟨areaIndex (2,3,7),true,(152479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 4, 359, 0, 394, 20, 392],⟨areaIndex (0,1,7),true,(27273/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 6, 360, 362, 364, 354, 32],⟨areaIndex (3,7,9),true,(67379/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(67379/500000)⟩, ⟨areaIndex (0,1,7),true,(27273/200000)⟩, ⟨areaIndex (2,3,7),true,(152479/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(101831/1000000)⟩, ⟨areaIndex (0,5,7),true,(11959/125000)⟩, ⟨areaIndex (5,7,8),true,(18263/125000)⟩,
   ⟨areaIndex (3,5,7),true,(43011/250000)⟩, ⟨areaIndex (4,5,7),true,(153813/1000000)⟩, ⟨areaIndex (4,7,8),true,(24291/200000)⟩,
   ⟨areaIndex (3,4,7),true,(41421/125000)⟩, ⟨areaIndex (2,7,9),true,(131679/1000000)⟩, ⟨areaIndex (2,3,4),false,(165123/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[13, 30, 354, 356, 29, 28, 4],⟨areaIndex (0,7,8),true,(57239/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[14, 31, 355, 357, 163, 377],⟨areaIndex (1,3,8),true,(7133/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[15, 32, 356, 358, 345, 34],⟨areaIndex (1,4,8),false,(117709/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[16, 33, 357, 359, 345, 344],⟨areaIndex (1,5,8),false,(764877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[17, 34, 358, 360, 39, 31, 23],⟨areaIndex (1,8,9),true,(109611/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[18, 35, 359, 361, 23, 47],⟨areaIndex (2,3,8),true,(115139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[19, 36, 360, 362, 20, 18],⟨areaIndex (2,5,8),false,(583593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[20, 37, 361, 363, 372, 56, 46],⟨areaIndex (2,8,9),true,(36377/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[21, 38, 362, 364, 8, 33, 359],⟨areaIndex (7,8,9),true,(118887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[346, 361, 362, 365, 11, 372, 19],⟨areaIndex (2,7,8),true,(106153/1000000)⟩⟩,
   .support 26 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [49, 22] ⟨areaIndex (2,4,9),true,(99137/500000)⟩, .regular ⟨.polynomial 47,[12, 40, 47],⟨areaIndex (0,1,3),true,(26041/62500)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(26041/62500)⟩, ⟨areaIndex (2,4,9),true,(99137/500000)⟩, ⟨areaIndex (2,7,8),true,(106153/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(118887/1000000)⟩, ⟨areaIndex (2,8,9),true,(36377/250000)⟩, ⟨areaIndex (2,5,8),false,(583593/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(115139/1000000)⟩, ⟨areaIndex (1,8,9),true,(109611/500000)⟩, ⟨areaIndex (1,5,8),false,(764877/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(117709/200000)⟩, ⟨areaIndex (1,3,8),true,(7133/40000)⟩, ⟨areaIndex (0,7,8),true,(57239/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 28,[13, 11, 381],⟨areaIndex (0,1,8),true,(343843/1000000)⟩⟩, .regular ⟨.polynomial 29,[402, 394, 23],⟨areaIndex (0,2,9),true,(317679/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[388, 383, 22],⟨areaIndex (1,4,8),true,(61491/200000)⟩⟩, .regular ⟨.polynomial 32,[386, 384, 20],⟨areaIndex (1,5,8),true,(41513/125000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 40, 372],⟨areaIndex (2,3,4),true,(152869/500000)⟩⟩, .regular ⟨.polynomial 49,[19, 378, 23],⟨areaIndex (2,3,5),true,(417523/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[381, 379, 25],⟨areaIndex (2,4,5),true,(339813/1000000)⟩⟩, .regular ⟨.polynomial 35,[380, 9, 24],⟨areaIndex (2,5,8),true,(345257/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[381, 30, 371],⟨areaIndex (2,5,9),true,(317679/1000000)⟩⟩, .regular ⟨.polynomial 48,[9, 406, 415, 42, 370],⟨areaIndex (0,3,5),true,(118891/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[402, 57, 400, 184, 362],⟨areaIndex (1,2,3),true,(11961/100000)⟩⟩, .regular ⟨.polynomial 37,[185, 392, 21, 397, 20],⟨areaIndex (1,3,7),true,(139197/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(139197/1000000)⟩, ⟨areaIndex (1,2,3),true,(11961/100000)⟩, ⟨areaIndex (0,3,5),true,(118891/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(317679/1000000)⟩, ⟨areaIndex (2,5,8),true,(345257/1000000)⟩, ⟨areaIndex (2,4,5),true,(339813/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(417523/1000000)⟩, ⟨areaIndex (2,3,4),true,(152869/500000)⟩, ⟨areaIndex (1,5,8),true,(41513/125000)⟩,
   ⟨areaIndex (1,4,8),true,(61491/200000)⟩, ⟨areaIndex (0,2,9),true,(317679/1000000)⟩, ⟨areaIndex (0,1,8),true,(343843/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 4,[1, 379, 186, 389, 35],⟨areaIndex (1,3,9),true,(2989/20000)⟩⟩, .regular ⟨.polynomial 6,[8, 379, 7, 381, 38],⟨areaIndex (2,3,8),true,(57653/500000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 381, 391, 43, 37],⟨areaIndex (3,5,9),true,(109743/500000)⟩⟩, .regular ⟨.polynomial 8,[43, 44, 412, 189, 371],⟨areaIndex (1,4,5),true,(129527/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 384, 414, 13, 48],⟨areaIndex (0,4,8),true,(6131/50000)⟩⟩, .regular ⟨.polynomial 11,[14, 383, 13, 385, 49],⟨areaIndex (4,5,8),true,(12041/100000)⟩⟩,
   .regular ⟨.polynomial 13,[192, 411, 385, 31, 5, 58, 370],⟨areaIndex (0,3,7),true,(141461/1000000)⟩⟩, .regular ⟨.polynomial 39,[52, 392, 40, 421, 0, 12, 45],⟨areaIndex (0,4,7),true,(9691/62500)⟩⟩,
   .regular ⟨.polynomial 43,[194, 11, 387, 47, 7, 13, 46],⟨areaIndex (1,4,9),true,(221473/500000)⟩⟩, .regular ⟨.polynomial 46,[402, 12, 24, 48, 28, 394, 26],⟨areaIndex (1,7,9),true,(1717/15625)⟩⟩,
   .regular ⟨.polynomial 44,[7, 397, 13, 43, 399, 41, 48],⟨areaIndex (4,7,9),true,(201777/1000000)⟩⟩, .regular ⟨.polynomial 40,[17, 387, 14, 391, 400, 5, 371],⟨areaIndex (2,4,8),true,(97741/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(97741/1000000)⟩, ⟨areaIndex (4,7,9),true,(201777/1000000)⟩, ⟨areaIndex (1,7,9),true,(1717/15625)⟩,
   ⟨areaIndex (1,4,9),true,(221473/500000)⟩, ⟨areaIndex (0,4,7),true,(9691/62500)⟩, ⟨areaIndex (0,3,7),true,(141461/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(12041/100000)⟩, ⟨areaIndex (0,4,8),true,(6131/50000)⟩, ⟨areaIndex (1,4,5),true,(129527/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(109743/500000)⟩, ⟨areaIndex (2,3,8),true,(57653/500000)⟩, ⟨areaIndex (1,3,9),true,(2989/20000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 41,[391, 16, 25, 390, 401, 6, 47],⟨areaIndex (5,8,9),true,(23839/125000)⟩⟩, .regular ⟨.polynomial 17,[38, 6, 13],⟨areaIndex (0,1,3),true,(417023/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[424, 9, 394],⟨areaIndex (0,3,4),true,(15431/50000)⟩⟩, .regular ⟨.polynomial 20,[382, 24, 395],⟨areaIndex (1,3,8),false,(9877/20000)⟩⟩,
   .regular ⟨.polynomial 45,[411, 6, 391],⟨areaIndex (1,5,9),true,(18493/62500)⟩⟩, .regular ⟨.polynomial 21,[15, 5, 397],⟨areaIndex (2,3,4),true,(306047/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[398, 396, 12],⟨areaIndex (3,4,5),true,(30641/100000)⟩⟩, .regular ⟨.polynomial 42,[20],⟨areaIndex (1,2,5),true,(11961/100000)⟩⟩,
   .regular ⟨.polynomial 24,[1],⟨areaIndex (2,3,5),false,(69359/100000)⟩⟩, .regular ⟨.polynomial 24,[27],⟨areaIndex (3,4,5),false,(582477/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(693953/1000000)⟩⟩, .regular ⟨.polynomial 25,[28],⟨areaIndex (2,3,4),false,(660187/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(660187/1000000)⟩, ⟨areaIndex (2,4,5),false,(693953/1000000)⟩, ⟨areaIndex (3,4,5),false,(582477/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(69359/100000)⟩, ⟨areaIndex (1,2,5),true,(11961/100000)⟩, ⟨areaIndex (3,4,5),true,(30641/100000)⟩,
   ⟨areaIndex (2,3,4),true,(306047/1000000)⟩, ⟨areaIndex (1,5,9),true,(18493/62500)⟩, ⟨areaIndex (1,3,8),false,(9877/20000)⟩,
   ⟨areaIndex (0,3,4),true,(15431/50000)⟩, ⟨areaIndex (0,1,3),true,(417023/1000000)⟩, ⟨areaIndex (5,8,9),true,(23839/125000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[224, 417, 47, 49, 34, 426, 40],⟨areaIndex (2,7,9),true,(131771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[396, 15, 430, 50, 10, 211, 404],⟨areaIndex (3,4,7),true,(20713/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[397, 16, 431, 51, 436, 48, 403],⟨areaIndex (3,7,8),true,(102751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[398, 17, 432, 52, 22, 36, 403],⟨areaIndex (4,7,8),true,(30377/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[398, 54, 21, 441, 437, 33, 9],⟨areaIndex (4,5,7),true,(153941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[398, 4, 434, 442, 31, 35, 26],⟨areaIndex (3,5,7),true,(172389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[399, 5, 435, 443, 57, 34, 17],⟨areaIndex (5,7,8),true,(73181/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[398, 5, 429, 31, 449, 33, 440],⟨areaIndex (0,5,7),true,(23923/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[399, 412, 41, 54, 406, 405],⟨areaIndex (0,1,8),false,(723527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[400, 413, 42, 55, 451, 35, 442],⟨areaIndex (0,5,8),true,(101901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[54, 3, 427, 429, 35, 40, 32],⟨areaIndex (2,3,7),true,(1223/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 5, 420, 0, 455, 21, 453],⟨areaIndex (0,1,7),true,(68223/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(68223/500000)⟩, ⟨areaIndex (2,3,7),true,(1223/8000)⟩, ⟨areaIndex (0,5,8),true,(101901/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(723527/1000000)⟩, ⟨areaIndex (0,5,7),true,(23923/250000)⟩, ⟨areaIndex (5,7,8),true,(73181/500000)⟩,
   ⟨areaIndex (3,5,7),true,(172389/1000000)⟩, ⟨areaIndex (4,5,7),true,(153941/1000000)⟩, ⟨areaIndex (4,7,8),true,(30377/250000)⟩,
   ⟨areaIndex (3,7,8),true,(102751/1000000)⟩, ⟨areaIndex (3,4,7),true,(20713/62500)⟩, ⟨areaIndex (2,7,9),true,(131771/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[13, 7, 421, 423, 425, 415, 33],⟨areaIndex (3,7,9),true,(134877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[15, 31, 415, 417, 30, 29, 5],⟨areaIndex (0,7,8),true,(114631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[16, 32, 416, 418, 224, 438],⟨areaIndex (1,3,8),true,(178589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[17, 33, 417, 419, 406, 35],⟨areaIndex (1,4,8),false,(11761/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[18, 34, 418, 420, 406, 405],⟨areaIndex (1,5,8),false,(382271/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[19, 35, 419, 421, 40, 32, 24],⟨areaIndex (1,8,9),true,(219691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[20, 36, 420, 422, 24, 48],⟨areaIndex (2,3,8),true,(115527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[21, 37, 421, 423, 22, 20],⟨areaIndex (2,5,8),false,(14577/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[22, 38, 422, 424, 433, 57, 47],⟨areaIndex (2,8,9),true,(145681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[23, 39, 423, 425, 8, 34, 420],⟨areaIndex (7,8,9),true,(7439/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[407, 422, 423, 426, 11, 433, 21],⟨areaIndex (2,7,8),true,(106219/1000000)⟩⟩, .support 26 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [50, 24] ⟨areaIndex (2,4,9),true,(24811/125000)⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(24811/125000)⟩, ⟨areaIndex (2,7,8),true,(106219/1000000)⟩, ⟨areaIndex (7,8,9),true,(7439/62500)⟩,
   ⟨areaIndex (2,8,9),true,(145681/1000000)⟩, ⟨areaIndex (2,5,8),false,(14577/25000)⟩, ⟨areaIndex (2,3,8),true,(115527/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(219691/1000000)⟩, ⟨areaIndex (1,5,8),false,(382271/500000)⟩, ⟨areaIndex (1,4,8),false,(11761/20000)⟩,
   ⟨areaIndex (1,3,8),true,(178589/1000000)⟩, ⟨areaIndex (0,7,8),true,(114631/1000000)⟩, ⟨areaIndex (3,7,9),true,(134877/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 27,[441, 21],⟨areaIndex (1,3,4),true,(702601/1000000)⟩⟩, .regular ⟨.polynomial 47,[13, 42, 49],⟨areaIndex (0,1,3),true,(26069/62500)⟩⟩,
   .regular ⟨.polynomial 28,[14, 12, 443],⟨areaIndex (0,1,8),true,(344077/1000000)⟩⟩, .regular ⟨.polynomial 29,[464, 456, 26],⟨areaIndex (0,2,9),true,(317771/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[450, 445, 24],⟨areaIndex (1,4,8),true,(76877/250000)⟩⟩, .regular ⟨.polynomial 32,[448, 446, 22],⟨areaIndex (1,5,8),true,(166181/500000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 42, 434],⟨areaIndex (2,3,4),true,(76567/250000)⟩⟩, .regular ⟨.polynomial 49,[20, 440, 25],⟨areaIndex (2,3,5),true,(52283/125000)⟩⟩,
   .regular ⟨.polynomial 34,[443, 441, 27],⟨areaIndex (2,4,5),true,(339941/1000000)⟩⟩, .regular ⟨.polynomial 35,[442, 10, 26],⟨areaIndex (2,5,8),true,(345581/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[443, 33, 433],⟨areaIndex (2,5,9),true,(317771/1000000)⟩⟩, .regular ⟨.polynomial 48,[9, 468, 477, 44, 432],⟨areaIndex (0,3,5),true,(23799/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(23799/200000)⟩, ⟨areaIndex (2,5,9),true,(317771/1000000)⟩, ⟨areaIndex (2,5,8),true,(345581/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(339941/1000000)⟩, ⟨areaIndex (2,3,5),true,(52283/125000)⟩, ⟨areaIndex (2,3,4),true,(76567/250000)⟩,
   ⟨areaIndex (1,5,8),true,(166181/500000)⟩, ⟨areaIndex (1,4,8),true,(76877/250000)⟩, ⟨areaIndex (0,2,9),true,(317771/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(344077/1000000)⟩, ⟨areaIndex (0,1,3),true,(26069/62500)⟩, ⟨areaIndex (1,3,4),true,(702601/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 2,[464, 59, 462, 11, 424],⟨areaIndex (1,2,3),true,(14961/125000)⟩⟩, .regular ⟨.polynomial 37,[12, 454, 22, 459, 21],⟨areaIndex (1,3,7),true,(871/6250)⟩⟩,
   .regular ⟨.polynomial 4,[1, 441, 13, 451, 38],⟨areaIndex (1,3,9),true,(29911/200000)⟩⟩, .regular ⟨.polynomial 5,[14, 441, 463, 443, 41],⟨areaIndex (1,3,8),true,(178593/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 442, 8, 444, 42],⟨areaIndex (2,3,8),true,(723/6250)⟩⟩, .regular ⟨.polynomial 7,[9, 444, 454, 46, 41],⟨areaIndex (3,5,9),true,(8797/40000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 446, 476, 13, 50],⟨areaIndex (0,4,8),true,(7669/62500)⟩⟩, .regular ⟨.polynomial 11,[14, 445, 13, 447, 51],⟨areaIndex (4,5,8),true,(120497/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[19, 473, 447, 32, 5, 60, 432],⟨areaIndex (0,3,7),true,(70781/500000)⟩⟩, .regular ⟨.polynomial 39,[54, 454, 43, 483, 0, 12, 48],⟨areaIndex (0,4,7),true,(97/625)⟩⟩,
   .regular ⟨.polynomial 43,[21, 11, 449, 50, 7, 13, 49],⟨areaIndex (1,4,9),true,(27707/62500)⟩⟩, .regular ⟨.polynomial 46,[464, 12, 25, 51, 29, 456, 27],⟨areaIndex (1,7,9),true,(110139/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(110139/1000000)⟩, ⟨areaIndex (1,4,9),true,(27707/62500)⟩, ⟨areaIndex (0,4,7),true,(97/625)⟩,
   ⟨areaIndex (0,3,7),true,(70781/500000)⟩, ⟨areaIndex (4,5,8),true,(120497/1000000)⟩, ⟨areaIndex (0,4,8),true,(7669/62500)⟩,
   ⟨areaIndex (3,5,9),true,(8797/40000)⟩, ⟨areaIndex (2,3,8),true,(723/6250)⟩, ⟨areaIndex (1,3,8),true,(178593/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(29911/200000)⟩, ⟨areaIndex (1,3,7),true,(871/6250)⟩, ⟨areaIndex (1,2,3),true,(14961/125000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 44,[6, 459, 13, 46, 461, 43, 51],⟨areaIndex (4,7,9),true,(40393/200000)⟩⟩, .regular ⟨.polynomial 40,[17, 449, 14, 453, 462, 5, 433],⟨areaIndex (2,4,8),true,(48923/500000)⟩⟩,
   .regular ⟨.polynomial 41,[453, 16, 26, 452, 463, 6, 50],⟨areaIndex (5,8,9),true,(9549/50000)⟩⟩, .regular ⟨.polynomial 17,[39, 6, 13],⟨areaIndex (0,1,3),true,(52171/125000)⟩⟩,
   .regular ⟨.polynomial 19,[486, 9, 456],⟨areaIndex (0,3,4),true,(9647/31250)⟩⟩, .regular ⟨.polynomial 20,[444, 24, 457],⟨areaIndex (1,3,8),false,(493797/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[473, 6, 453],⟨areaIndex (1,5,9),true,(296139/1000000)⟩⟩, .regular ⟨.polynomial 21,[14, 5, 459],⟨areaIndex (2,3,4),true,(153263/500000)⟩⟩,
   .regular ⟨.polynomial 22,[460, 458, 12],⟨areaIndex (3,4,5),true,(306497/1000000)⟩⟩, .regular ⟨.polynomial 42,[20],⟨areaIndex (1,2,5),true,(14961/125000)⟩⟩,
   .regular ⟨.polynomial 24,[1],⟨areaIndex (2,3,5),false,(693503/1000000)⟩⟩, .regular ⟨.polynomial 24,[27],⟨areaIndex (3,4,5),false,(72717/125000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(72717/125000)⟩, ⟨areaIndex (2,3,5),false,(693503/1000000)⟩, ⟨areaIndex (1,2,5),true,(14961/125000)⟩,
   ⟨areaIndex (3,4,5),true,(306497/1000000)⟩, ⟨areaIndex (2,3,4),true,(153263/500000)⟩, ⟨areaIndex (1,5,9),true,(296139/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(493797/1000000)⟩, ⟨areaIndex (0,3,4),true,(9647/31250)⟩, ⟨areaIndex (0,1,3),true,(52171/125000)⟩,
   ⟨areaIndex (5,8,9),true,(9549/50000)⟩, ⟨areaIndex (2,4,8),true,(48923/500000)⟩, ⟨areaIndex (4,7,9),true,(40393/200000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(346737/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[52, 478, 47, 49, 33, 487, 40],⟨areaIndex (2,7,9),true,(65913/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[457, 14, 491, 50, 9, 37, 465],⟨areaIndex (3,4,7),true,(331431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[458, 15, 492, 51, 497, 23, 464],⟨areaIndex (3,7,8),true,(51391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[459, 16, 493, 52, 21, 35, 464],⟨areaIndex (4,7,8),true,(24307/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[459, 54, 20, 502, 498, 32, 8],⟨areaIndex (4,5,7),true,(76999/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[459, 4, 495, 503, 30, 34, 24],⟨areaIndex (3,5,7),true,(172623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[460, 5, 496, 504, 57, 33, 16],⟨areaIndex (5,7,8),true,(36623/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[459, 5, 490, 30, 510, 32, 501],⟨areaIndex (0,5,7),true,(95703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[52, 1, 486, 488, 32, 37, 28],⟨areaIndex (2,3,7),true,(76627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 3, 479, 0, 514, 18, 512],⟨areaIndex (0,1,7),true,(68249/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 5, 480, 482, 484, 474, 29],⟨areaIndex (3,7,9),true,(26993/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(26993/200000)⟩, ⟨areaIndex (0,1,7),true,(68249/500000)⟩, ⟨areaIndex (2,3,7),true,(76627/500000)⟩,
   ⟨areaIndex (0,5,7),true,(95703/1000000)⟩, ⟨areaIndex (5,7,8),true,(36623/250000)⟩, ⟨areaIndex (3,5,7),true,(172623/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(76999/500000)⟩, ⟨areaIndex (4,7,8),true,(24307/200000)⟩, ⟨areaIndex (3,7,8),true,(51391/500000)⟩,
   ⟨areaIndex (3,4,7),true,(331431/1000000)⟩, ⟨areaIndex (2,7,9),true,(65913/500000)⟩, ⟨areaIndex (2,4,5),false,(346737/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[12, 28, 474, 476, 27, 26, 3],⟨areaIndex (0,7,8),true,(114713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[13, 29, 475, 477, 34, 26, 18],⟨areaIndex (1,8,9),true,(4399/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[14, 30, 476, 478, 15, 13],⟨areaIndex (2,5,8),false,(582631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[15, 31, 477, 479, 3, 26, 474],⟨areaIndex (7,8,9),true,(14889/125000)⟩⟩,
   .regular ⟨.polynomial 27,[493, 12],⟨areaIndex (1,3,4),true,(87829/125000)⟩⟩, .regular ⟨.polynomial 28,[6, 4, 494],⟨areaIndex (0,1,8),true,(344211/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[500, 495, 13],⟨areaIndex (1,4,8),true,(61507/200000)⟩⟩, .regular ⟨.polynomial 36,[488, 17, 478],⟨areaIndex (2,5,9),true,(158913/500000)⟩⟩,
   .regular ⟨.polynomial 5,[3, 482, 504, 484, 20],⟨areaIndex (1,3,8),true,(7153/40000)⟩⟩, .regular ⟨.polynomial 10,[3, 485, 515, 2, 27],⟨areaIndex (0,4,8),true,(122747/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[499, 2, 6, 24, 8, 491, 7],⟨areaIndex (1,7,9),true,(110309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[478, 0, 512, 12, 517, 2, 484],⟨areaIndex (3,7,8),true,(12851/125000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(12851/125000)⟩, ⟨areaIndex (1,7,9),true,(110309/1000000)⟩, ⟨areaIndex (0,4,8),true,(122747/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(7153/40000)⟩, ⟨areaIndex (2,5,9),true,(158913/500000)⟩, ⟨areaIndex (1,4,8),true,(61507/200000)⟩,
   ⟨areaIndex (0,1,8),true,(344211/1000000)⟩, ⟨areaIndex (1,3,4),true,(87829/125000)⟩, ⟨areaIndex (7,8,9),true,(14889/125000)⟩,
   ⟨areaIndex (2,5,8),false,(582631/1000000)⟩, ⟨areaIndex (1,8,9),true,(4399/20000)⟩, ⟨areaIndex (0,7,8),true,(114713/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[479, 1, 513, 13, 2, 5, 484],⟨areaIndex (4,7,8),true,(2431/20000)⟩⟩, .regular ⟨.polynomial 27,[502, 1],⟨areaIndex (1,3,4),true,(351329/500000)⟩⟩,
   .regular ⟨.polynomial 31,[508, 503, 1],⟨areaIndex (1,4,8),true,(6151/20000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(6151/20000)⟩, ⟨areaIndex (1,3,4),true,(351329/500000)⟩, ⟨areaIndex (4,7,8),true,(2431/20000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(351329/500000)⟩,
   ⟨areaIndex (1,4,8),true,(6151/20000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state39.contains) = true := by decide +kernel
  intro e he
  exact hb40 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmpmmStage1
