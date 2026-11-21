module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmpmpmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpmmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(13861/25000)), ((21139/200000),(122539/250000)), ((124279/250000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(285841/500000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((88119/200000),(907/1000)), ((2919/15625),(375767/500000)), ((39739/200000),(630859/1000000)), ((101793/200000),(907/1000)), ((159939/200000),(1)), ((119863/1000000),(157/250))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(188327795891/250000000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,9),false,(187174097/250000000)⟩,
   ⟨areaIndex (1,5,9),false,(48034073/50000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(285841/500000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (188327795891/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (187174097/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (48034073/50000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (285841/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,3,4,7,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,0,3,4,5⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 2 4 5 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 3 4 7 8 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 4 0 2 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 4 0 5 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 4 3 5 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 7 0 1 4 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 3 5 1 2 4 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 3 5 1 4 7 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 3 8 0 4 5 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 4 8 0 1 3 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 5 8 0 1 3 4

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 5 8 0 3 4 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 7 8 1 3 4 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,1,3,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,2,3,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,2,4,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,3,4,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,5,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,2,4,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,3,4,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,3,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (1,4,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (1,7,8,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (2,3,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (2,4,5,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,5,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (4,5,8,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def terms39 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms43 : SignedPoly := [((1),[(0,5,9),(2,5,9)]), ((1023/1000),[(0,5,9)]), ((1023/1000),[(0,2,5)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms44 : SignedPoly := [((1),[(0,1,3),(1,3,8)]), ((-1023/1000),[(0,1,3)]), ((1023/1000),[(0,1,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 8) (e := 3) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms45 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation49 : Relation := .fan (0,1,3) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (0,2,4) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,3,4) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (0,4,7) 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (0,5,9) 7

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (1,2,4) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (1,3,4) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (2,3,4) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (2,3,8) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (2,4,5) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (2,4,9) 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .fan (2,8,9) 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (4,5,7) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (4,5,9) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨3,0,4,5,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 0 8 1 2 4 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 1 3 0 4 5 9

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 2 4 0 1 3 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 5 8 0 2 3 4

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 8 9 1 3 4 7

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (3,4,5,8)

def clause73 : Clause := [(relation73.index facts true).getD []]

def terms74 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause74 : Clause := [(terms74.index facts).getD []]

theorem clause74_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause74).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms74 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms74,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation75 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 0 7 1 2 4 9

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 2 4 1 3 7 9

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 3 7 1 2 4 9

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 7 9 2 3 4 5

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 0 3 1 4 7 8

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .affine (0,3,5,8)

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .affine (0,4,7,8)

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .fan (1,3,8) 7

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .six 0 3 1 2 4 8

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 0 7 3 4 5 9

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .six 2 7 0 3 5 8

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .six 3 8 0 1 4 5

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .affine (0,1,4,5)

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .affine (1,3,5,8)

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .affine (2,3,4,7)

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .affine (2,3,5,7)

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .six 3 7 0 1 5 8

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨7,0,1,4,9⟩

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .plucker ⟨7,0,4,8,9⟩

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .plucker ⟨8,0,4,5,7⟩

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .six 2 4 0 3 5 8

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .six 3 7 1 2 8 9

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .affine (4,5,7,8)

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .six 5 9 0 4 7 8

def clause104 : Clause := [(relation104.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   clause39_holds S hbox hs,
   clause40_holds S hbox hs,
   clause41_holds S hbox hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   clause74_holds S hs,
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 37, 23],⟨areaIndex (1,3,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 1,[2, 22, 18],⟨areaIndex (3,4,8),false,(79607/200000)⟩⟩,
   .regular ⟨.polynomial 2,[62, 38, 60, 45, 10],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩, .regular ⟨.polynomial 3,[48, 42, 46, 45, 7],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[44, 40, 43, 42, 11],⟨areaIndex (1,7,9),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 5,[63, 29, 59, 47, 17],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩,
   .regular ⟨.polynomial 6,[48, 35, 43, 41, 14],⟨areaIndex (3,4,8),true,(116627/1000000)⟩⟩, .regular ⟨.polynomial 7,[44, 35, 43, 36, 15],⟨areaIndex (4,8,9),true,(116627/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 25, 39, 29, 9],⟨areaIndex (2,5,8),true,(13833/125000)⟩⟩, .regular ⟨.polynomial 9,[6, 37, 60, 52, 13],⟨areaIndex (0,2,9),true,(102073/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[65, 26, 59, 32, 21],⟨areaIndex (3,5,9),true,(58961/500000)⟩⟩, .regular ⟨.polynomial 11,[54, 33, 47, 43, 13],⟨areaIndex (1,3,9),true,(97757/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(97757/1000000)⟩, ⟨areaIndex (3,5,9),true,(58961/500000)⟩, ⟨areaIndex (0,2,9),true,(102073/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(13833/125000)⟩, ⟨areaIndex (4,8,9),true,(116627/1000000)⟩, ⟨areaIndex (3,4,8),true,(116627/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(4431/40000)⟩, ⟨areaIndex (1,7,9),true,(101183/1000000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(47927/500000)⟩, ⟨areaIndex (3,4,8),false,(79607/200000)⟩, ⟨areaIndex (1,3,8),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[43, 52, 30, 8, 42, 53, 19],⟨areaIndex (2,5,7),true,(25959/250000)⟩⟩, .regular ⟨.polynomial 13,[28, 1, 26, 55, 5, 53, 12],⟨areaIndex (4,7,9),true,(11927/100000)⟩⟩,
   .regular ⟨.polynomial 14,[39, 72, 60, 59, 4, 51, 18],⟨areaIndex (0,2,8),true,(130629/1000000)⟩⟩, .regular ⟨.polynomial 15,[29, 73, 62, 9, 64, 53, 19],⟨areaIndex (0,5,7),true,(109551/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[30, 58, 36, 10, 5, 54, 20],⟨areaIndex (3,5,7),true,(60239/500000)⟩⟩, .regular ⟨.polynomial 17,[75, 43, 68, 61, 14, 47, 21],⟨areaIndex (0,2,7),true,(93129/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[63, 39, 47, 59, 55, 52, 19],⟨areaIndex (1,2,8),true,(176901/1000000)⟩⟩, .regular ⟨.polynomial 19,[57, 40, 34, 60, 56, 2, 20],⟨areaIndex (1,7,8),true,(16231/125000)⟩⟩,
   .regular ⟨.polynomial 20,[74, 39, 69, 13, 71, 41, 20],⟨areaIndex (0,3,8),true,(140353/1000000)⟩⟩, .regular ⟨.polynomial 21,[80, 36, 61, 73, 77, 58, 19],⟨areaIndex (0,1,7),true,(54323/500000)⟩⟩,
   .regular ⟨.polynomial 22,[81, 39, 64, 72, 80, 43, 34],⟨areaIndex (1,5,8),true,(118183/1000000)⟩⟩, .regular ⟨.polynomial 23,[45, 73, 74, 44, 78, 40, 35],⟨areaIndex (5,8,9),true,(14599/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(14599/125000)⟩, ⟨areaIndex (1,5,8),true,(118183/1000000)⟩, ⟨areaIndex (0,1,7),true,(54323/500000)⟩,
   ⟨areaIndex (0,3,8),true,(140353/1000000)⟩, ⟨areaIndex (1,7,8),true,(16231/125000)⟩, ⟨areaIndex (1,2,8),true,(176901/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(93129/1000000)⟩, ⟨areaIndex (3,5,7),true,(60239/500000)⟩, ⟨areaIndex (0,5,7),true,(109551/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(130629/1000000)⟩, ⟨areaIndex (4,7,9),true,(11927/100000)⟩, ⟨areaIndex (2,5,7),true,(25959/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[66, 37, 46, 4, 12, 39, 28],⟨areaIndex (3,7,8),true,(47919/500000)⟩⟩, .regular ⟨.polynomial 25,[3, 81, 65],⟨areaIndex (0,1,3),true,(147323/500000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 82, 59],⟨areaIndex (0,2,3),true,(279129/1000000)⟩⟩, .regular ⟨.polynomial 27,[12, 79, 56],⟨areaIndex (0,2,4),true,(316629/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 80, 21],⟨areaIndex (0,3,4),true,(17499/50000)⟩⟩, .regular ⟨.polynomial 29,[13, 76, 43],⟨areaIndex (0,5,9),true,(295551/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[11, 67, 59],⟨areaIndex (1,2,4),true,(362901/1000000)⟩⟩, .regular ⟨.polynomial 31,[38, 68, 24],⟨areaIndex (1,3,8),false,(342339/500000)⟩⟩,
   .regular ⟨.polynomial 32,[72, 12, 7],⟨areaIndex (1,3,8),true,(159343/500000)⟩⟩, .regular ⟨.polynomial 33,[70, 13, 48],⟨areaIndex (1,4,7),true,(39481/125000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 29, 47],⟨areaIndex (1,8,9),true,(324031/1000000)⟩⟩, .regular ⟨.polynomial 35,[68, 62, 10],⟨areaIndex (2,3,8),true,(140919/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(140919/500000)⟩, ⟨areaIndex (1,8,9),true,(324031/1000000)⟩, ⟨areaIndex (1,4,7),true,(39481/125000)⟩,
   ⟨areaIndex (1,3,8),true,(159343/500000)⟩, ⟨areaIndex (1,3,8),false,(342339/500000)⟩, ⟨areaIndex (1,2,4),true,(362901/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(295551/1000000)⟩, ⟨areaIndex (0,3,4),true,(17499/50000)⟩, ⟨areaIndex (0,2,4),true,(316629/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(279129/1000000)⟩, ⟨areaIndex (0,1,3),true,(147323/500000)⟩, ⟨areaIndex (3,7,8),true,(47919/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[65, 27, 53],⟨areaIndex (2,4,5),true,(37083/125000)⟩⟩, .regular ⟨.polynomial 37,[24, 63, 51],⟨areaIndex (2,5,9),true,(72459/250000)⟩⟩,
   .regular ⟨.polynomial 38,[55, 30, 14],⟨areaIndex (4,5,9),true,(326419/1000000)⟩⟩, .regular ⟨.polynomial 39,[10],⟨areaIndex (0,1,3),false,(32501/50000)⟩⟩,
   .regular ⟨.polynomial 39,[14],⟨areaIndex (0,3,4),false,(352677/500000)⟩⟩, .regular ⟨.polynomial 40,[83],⟨areaIndex (0,1,4),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 41,[3],⟨areaIndex (2,5,9),false,(673581/1000000)⟩⟩, .regular ⟨.polynomial 41,[5],⟨areaIndex (4,5,9),false,(177541/250000)⟩⟩,
   .support 42 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [99, 4] ⟨areaIndex (1,3,9),true,(101721/1000000)⟩, .support 43 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [15, 2] ⟨areaIndex (0,2,5),true,(100949/1000000)⟩,
   .support 44 ⟨areaIndex (0,1,3), areaIndex (1,3,8), areaIndex (0,1,8), (1023/1000)⟩ [20, 14] ⟨areaIndex (0,1,8),true,(24361/250000)⟩, .regular ⟨.polynomial 45,[10],⟨areaIndex (2,3,4),false,(87917/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(87917/125000)⟩, ⟨areaIndex (0,1,8),true,(24361/250000)⟩, ⟨areaIndex (0,2,5),true,(100949/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(101721/1000000)⟩, ⟨areaIndex (4,5,9),false,(177541/250000)⟩, ⟨areaIndex (2,5,9),false,(673581/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,3,4),false,(352677/500000)⟩, ⟨areaIndex (0,1,3),false,(32501/50000)⟩,
   ⟨areaIndex (4,5,9),true,(326419/1000000)⟩, ⟨areaIndex (2,5,9),true,(72459/250000)⟩, ⟨areaIndex (2,4,5),true,(37083/125000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[8, 88, 104, 26, 6, 7],⟨areaIndex (0,4,7),false,(547301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[9, 89, 105, 27, 107, 56],⟨areaIndex (1,4,7),false,(623283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[10, 90, 106, 28, 21, 92],⟨areaIndex (3,4,7),true,(37341/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[11, 91, 107, 29, 101, 28, 72],⟨areaIndex (5,7,8),true,(48301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[3, 67, 100, 104, 107, 74, 72],⟨areaIndex (3,8,9),true,(62303/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[4, 68, 101, 105, 104, 39],⟨areaIndex (4,8,9),true,(69097/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[65, 40, 101, 107, 114, 23, 97],⟨areaIndex (1,2,7),true,(121519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[66, 1, 101, 107, 115, 24, 98],⟨areaIndex (1,2,8),true,(178557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[66, 70, 103, 40, 35, 77, 3],⟨areaIndex (3,7,8),true,(101937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,1,3, true⟩,[65, 86, 94, 1, 53, 64],⟨areaIndex (1,3,8),false,(166947/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[66, 87, 95, 2, 67, 10],⟨areaIndex (2,3,8),false,(617913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,5, true⟩,[66, 8, 25, 99, 100, 53],⟨areaIndex (1,5,7),true,(39607/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(39607/250000)⟩, ⟨areaIndex (2,3,8),false,(617913/1000000)⟩, ⟨areaIndex (1,3,8),false,(166947/250000)⟩,
   ⟨areaIndex (3,7,8),true,(101937/1000000)⟩, ⟨areaIndex (1,2,8),true,(178557/1000000)⟩, ⟨areaIndex (1,2,7),true,(121519/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(69097/500000)⟩, ⟨areaIndex (3,8,9),true,(62303/500000)⟩, ⟨areaIndex (5,7,8),true,(48301/500000)⟩,
   ⟨areaIndex (3,4,7),true,(37341/250000)⟩, ⟨areaIndex (1,4,7),false,(623283/1000000)⟩, ⟨areaIndex (0,4,7),false,(547301/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,1,9, false⟩,[67, 9, 26, 100, 15, 96],⟨areaIndex (1,7,9),true,(21619/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[3, 4, 41, 101, 104, 93, 86],⟨areaIndex (2,7,9),true,(118903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[12, 77, 42, 99, 104, 11],⟨areaIndex (3,4,8),true,(62919/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[67, 49, 2, 29, 120, 117, 33],⟨areaIndex (0,5,7),true,(20567/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[68, 10, 29, 101, 121, 118, 34],⟨areaIndex (0,5,8),true,(114063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[69, 11, 30, 102, 72, 20],⟨areaIndex (1,3,8),false,(652533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[70, 12, 31, 103, 70],⟨areaIndex (1,8,9),false,(663111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[70, 81, 6, 7, 34, 88, 14],⟨areaIndex (3,7,8),true,(6003/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[1, 81, 7, 48, 110, 5, 90],⟨areaIndex (3,4,7),true,(91321/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[2, 82, 8, 49, 105, 15],⟨areaIndex (4,7,9),true,(119859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[11, 2, 97, 103, 130, 44, 23],⟨areaIndex (0,1,7),true,(124017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[28, 85, 9, 58, 35, 92, 18],⟨areaIndex (3,7,8),true,(15493/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(15493/125000)⟩, ⟨areaIndex (0,1,7),true,(124017/1000000)⟩, ⟨areaIndex (4,7,9),true,(119859/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(91321/500000)⟩, ⟨areaIndex (3,7,8),true,(6003/50000)⟩, ⟨areaIndex (1,8,9),false,(663111/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(652533/1000000)⟩, ⟨areaIndex (0,5,8),true,(114063/1000000)⟩, ⟨areaIndex (0,5,7),true,(20567/125000)⟩,
   ⟨areaIndex (3,4,8),true,(62919/500000)⟩, ⟨areaIndex (2,7,9),true,(118903/1000000)⟩, ⟨areaIndex (1,7,9),true,(21619/200000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[73, 89, 93, 9, 46, 130, 129],⟨areaIndex (0,1,8),true,(127131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[74, 90, 94, 10, 46, 45, 27],⟨areaIndex (0,2,8),true,(81833/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[75, 91, 95, 11, 130, 127, 10],⟨areaIndex (0,7,8),true,(138031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[76, 92, 96, 12, 130, 126, 45],⟨areaIndex (0,8,9),true,(348649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[77, 93, 97, 13, 110, 39],⟨areaIndex (2,5,8),true,(28369/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[78, 94, 98, 14, 97, 7, 91],⟨areaIndex (7,8,9),true,(24319/250000)⟩⟩,
   .regular ⟨.polynomial 46,[93, 0],⟨areaIndex (0,4,9),true,(348563/500000)⟩⟩, .regular ⟨.polynomial 47,[7, 94],⟨areaIndex (1,3,4),true,(361897/500000)⟩⟩,
   .regular ⟨.polynomial 48,[95, 2],⟨areaIndex (1,4,9),true,(348563/500000)⟩⟩, .regular ⟨.polynomial 49,[10, 137, 121],⟨areaIndex (0,1,3),true,(310017/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 134, 111],⟨areaIndex (0,2,4),true,(174833/500000)⟩⟩, .regular ⟨.polynomial 51,[62, 135, 20],⟨areaIndex (0,3,4),true,(359191/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(359191/1000000)⟩, ⟨areaIndex (0,2,4),true,(174833/500000)⟩, ⟨areaIndex (0,1,3),true,(310017/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(348563/500000)⟩, ⟨areaIndex (1,3,4),true,(361897/500000)⟩, ⟨areaIndex (0,4,9),true,(348563/500000)⟩,
   ⟨areaIndex (7,8,9),true,(24319/250000)⟩, ⟨areaIndex (2,5,8),true,(28369/250000)⟩, ⟨areaIndex (0,8,9),true,(348649/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(138031/1000000)⟩, ⟨areaIndex (0,2,8),true,(81833/500000)⟩, ⟨areaIndex (0,1,8),true,(127131/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 52,[136, 9, 99],⟨areaIndex (0,4,7),true,(324031/1000000)⟩⟩, .regular ⟨.polynomial 53,[21, 132, 99],⟨areaIndex (0,5,9),true,(43817/125000)⟩⟩,
   .regular ⟨.polynomial 54,[30, 123, 115],⟨areaIndex (1,2,4),true,(364557/1000000)⟩⟩, .regular ⟨.polynomial 55,[94, 127, 18],⟨areaIndex (1,4,7),false,(618663/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[121, 118, 19],⟨areaIndex (2,3,4),true,(184321/500000)⟩⟩, .regular ⟨.polynomial 57,[122, 116, 17],⟨areaIndex (2,3,8),true,(38743/125000)⟩⟩,
   .regular ⟨.polynomial 58,[119, 13, 107],⟨areaIndex (2,4,5),true,(74869/250000)⟩⟩, .regular ⟨.polynomial 59,[121, 29, 21],⟨areaIndex (2,4,9),true,(165881/500000)⟩⟩,
   .regular ⟨.polynomial 60,[119, 30, 14],⟨areaIndex (2,8,9),true,(309179/1000000)⟩⟩, .regular ⟨.polynomial 1,[30, 114, 110],⟨areaIndex (3,4,5),true,(155919/500000)⟩⟩,
   .regular ⟨.polynomial 61,[111, 109, 42],⟨areaIndex (4,5,7),true,(141301/500000)⟩⟩, .regular ⟨.polynomial 62,[112, 41, 71],⟨areaIndex (4,5,9),true,(173993/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(173993/500000)⟩, ⟨areaIndex (4,5,7),true,(141301/500000)⟩, ⟨areaIndex (3,4,5),true,(155919/500000)⟩,
   ⟨areaIndex (2,8,9),true,(309179/1000000)⟩, ⟨areaIndex (2,4,9),true,(165881/500000)⟩, ⟨areaIndex (2,4,5),true,(74869/250000)⟩,
   ⟨areaIndex (2,3,8),true,(38743/125000)⟩, ⟨areaIndex (2,3,4),true,(184321/500000)⟩, ⟨areaIndex (1,4,7),false,(618663/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(364557/1000000)⟩, ⟨areaIndex (0,5,9),true,(43817/125000)⟩, ⟨areaIndex (0,4,7),true,(324031/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 63,[14, 150, 153, 12, 54],⟨areaIndex (0,3,5),true,(101693/500000)⟩⟩, .regular ⟨.polynomial 2,[157, 16, 155, 140, 105],⟨areaIndex (0,1,9),true,(96229/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[11, 53, 141, 18, 102],⟨areaIndex (1,2,3),true,(58367/500000)⟩⟩, .regular ⟨.polynomial 4,[139, 18, 54, 65, 106],⟨areaIndex (1,7,9),true,(5421/50000)⟩⟩,
   .regular ⟨.polynomial 64,[3, 122, 155, 6, 59],⟨areaIndex (3,5,9),true,(75081/500000)⟩⟩, .regular ⟨.polynomial 65,[2, 123, 21, 133, 53],⟨areaIndex (1,3,9),true,(5557/50000)⟩⟩,
   .regular ⟨.polynomial 5,[160, 8, 156, 22, 61],⟨areaIndex (1,4,5),true,(142159/1000000)⟩⟩, .regular ⟨.polynomial 66,[155, 33, 24, 118, 54],⟨areaIndex (4,8,9),true,(5553/40000)⟩⟩,
   .regular ⟨.polynomial 67,[24, 119, 141, 35, 16],⟨areaIndex (3,4,8),true,(136259/1000000)⟩⟩, .regular ⟨.polynomial 68,[18, 29, 13, 32, 148, 157, 109],⟨areaIndex (0,2,8),true,(198957/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[160, 4, 10, 24, 20, 26, 117],⟨areaIndex (1,3,5),true,(84517/200000)⟩⟩, .regular ⟨.polynomial 12,[16, 147, 12, 8, 137, 0, 114],⟨areaIndex (2,5,7),true,(13997/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(13997/125000)⟩, ⟨areaIndex (1,3,5),true,(84517/200000)⟩, ⟨areaIndex (0,2,8),true,(198957/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(136259/1000000)⟩, ⟨areaIndex (4,8,9),true,(5553/40000)⟩, ⟨areaIndex (1,4,5),true,(142159/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(5557/50000)⟩, ⟨areaIndex (3,5,9),true,(75081/500000)⟩, ⟨areaIndex (1,7,9),true,(5421/50000)⟩,
   ⟨areaIndex (1,2,3),true,(58367/500000)⟩, ⟨areaIndex (0,1,9),true,(96229/1000000)⟩, ⟨areaIndex (0,3,5),true,(101693/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 13,[123, 6, 30, 28, 4, 148, 42],⟨areaIndex (4,7,9),true,(35881/250000)⟩⟩, .regular ⟨.polynomial 16,[123, 29, 129, 6, 8, 75, 113],⟨areaIndex (3,5,7),true,(28617/200000)⟩⟩,
   .regular ⟨.polynomial 70,[28, 140, 150, 27, 166, 23, 62],⟨areaIndex (0,1,7),true,(16929/125000)⟩⟩, .regular ⟨.polynomial 17,[169, 49, 32, 56, 13, 141, 115],⟨areaIndex (0,2,7),true,(23757/200000)⟩⟩,
   .regular ⟨.polynomial 18,[25, 133, 141, 5, 149, 146, 113],⟨areaIndex (1,2,8),true,(191579/1000000)⟩⟩, .regular ⟨.polynomial 19,[79, 134, 128, 6, 150, 3, 114],⟨areaIndex (1,7,8),true,(14037/100000)⟩⟩,
   .regular ⟨.polynomial 20,[168, 61, 28, 9, 35, 135, 70],⟨areaIndex (0,3,8),true,(174867/1000000)⟩⟩, .regular ⟨.polynomial 22,[33, 132, 35, 50, 173, 136, 74],⟨areaIndex (1,5,8),true,(10741/62500)⟩⟩,
   .regular ⟨.polynomial 71,[89, 133, 27, 51, 33, 137, 75],⟨areaIndex (2,5,8),true,(142519/1000000)⟩⟩, .regular ⟨.polynomial 23,[139, 52, 38, 138, 172, 134, 76],⟨areaIndex (5,8,9),true,(143739/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[38, 40, 84, 65, 158, 14, 51],⟨areaIndex (3,4,7),true,(184999/1000000)⟩⟩, .regular ⟨.polynomial 25,[8, 175, 159],⟨areaIndex (0,1,3),true,(40179/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(40179/125000)⟩, ⟨areaIndex (3,4,7),true,(184999/1000000)⟩, ⟨areaIndex (5,8,9),true,(143739/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(142519/1000000)⟩, ⟨areaIndex (1,5,8),true,(10741/62500)⟩, ⟨areaIndex (0,3,8),true,(174867/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(14037/100000)⟩, ⟨areaIndex (1,2,8),true,(191579/1000000)⟩, ⟨areaIndex (0,2,7),true,(23757/200000)⟩,
   ⟨areaIndex (0,1,7),true,(16929/125000)⟩, ⟨areaIndex (3,5,7),true,(28617/200000)⟩, ⟨areaIndex (4,7,9),true,(35881/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 26,[8, 176, 153],⟨areaIndex (0,2,3),true,(60957/200000)⟩⟩, .regular ⟨.polynomial 27,[15, 173, 150],⟨areaIndex (0,2,4),true,(384957/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 174, 17],⟨areaIndex (0,3,4),true,(202063/500000)⟩⟩, .regular ⟨.polynomial 30,[10, 160, 152],⟨areaIndex (1,2,4),true,(377579/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[161, 10, 139],⟨areaIndex (1,4,7),true,(32637/100000)⟩⟩, .regular ⟨.polynomial 34,[11, 25, 47],⟨areaIndex (1,8,9),true,(173033/500000)⟩⟩,
   .regular ⟨.polynomial 36,[155, 9, 143],⟨areaIndex (2,4,5),true,(328519/1000000)⟩⟩, .regular ⟨.polynomial 37,[19, 65, 141],⟨areaIndex (2,5,9),true,(323879/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[23, 149, 145],⟨areaIndex (3,4,5),true,(322259/1000000)⟩⟩, .regular ⟨.polynomial 38,[146, 25, 11],⟨areaIndex (4,5,9),true,(93891/250000)⟩⟩,
   .regular ⟨.polynomial 39,[7],⟨areaIndex (0,1,3),false,(297937/500000)⟩⟩, .regular ⟨.polynomial 39,[11],⟨areaIndex (0,3,4),false,(84821/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(84821/125000)⟩, ⟨areaIndex (0,1,3),false,(297937/500000)⟩, ⟨areaIndex (4,5,9),true,(93891/250000)⟩,
   ⟨areaIndex (3,4,5),true,(322259/1000000)⟩, ⟨areaIndex (2,5,9),true,(323879/1000000)⟩, ⟨areaIndex (2,4,5),true,(328519/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(173033/500000)⟩, ⟨areaIndex (1,4,7),true,(32637/100000)⟩, ⟨areaIndex (1,2,4),true,(377579/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(202063/500000)⟩, ⟨areaIndex (0,2,4),true,(384957/1000000)⟩, ⟨areaIndex (0,2,3),true,(60957/200000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 40,[52],⟨areaIndex (0,1,4),false,(138103/500000)⟩⟩, .regular ⟨.polynomial 41,[3],⟨areaIndex (2,5,9),false,(156109/250000)⟩⟩,
   .regular ⟨.polynomial 41,[6],⟨areaIndex (4,5,9),false,(676121/1000000)⟩⟩, .support 42 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [190, 4] ⟨areaIndex (1,3,9),true,(14561/125000)⟩,
   .support 43 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [50, 2] ⟨areaIndex (0,2,5),true,(136569/1000000)⟩, .regular ⟨.polynomial 74,[8],⟨areaIndex (2,3,5),false,(677741/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[11],⟨areaIndex (2,3,4),false,(671481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[8, 179, 195, 28, 6, 7],⟨areaIndex (0,4,7),false,(63733/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[9, 180, 196, 29, 198, 147],⟨areaIndex (1,4,7),false,(119731/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[10, 181, 197, 30, 76, 25, 162],⟨areaIndex (5,7,8),true,(54297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[2, 157, 67, 194, 197, 164, 162],⟨areaIndex (3,8,9),true,(63463/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[3, 158, 68, 195, 64, 34],⟨areaIndex (4,8,9),true,(30667/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(30667/200000)⟩, ⟨areaIndex (3,8,9),true,(63463/500000)⟩, ⟨areaIndex (5,7,8),true,(54297/500000)⟩,
   ⟨areaIndex (1,4,7),false,(119731/200000)⟩, ⟨areaIndex (0,4,7),false,(63733/125000)⟩, ⟨areaIndex (2,3,4),false,(671481/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(677741/1000000)⟩, ⟨areaIndex (0,2,5),true,(136569/1000000)⟩, ⟨areaIndex (1,3,9),true,(14561/125000)⟩,
   ⟨areaIndex (4,5,9),false,(676121/1000000)⟩, ⟨areaIndex (2,5,9),false,(156109/250000)⟩, ⟨areaIndex (0,1,4),false,(138103/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[155, 0, 68, 196, 204, 20, 187],⟨areaIndex (1,2,8),true,(20573/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,9, false⟩,[152, 26, 20, 185, 9, 64],⟨areaIndex (1,7,9),true,(57503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[80, 74, 32, 186, 189, 178, 53],⟨areaIndex (2,7,9),true,(12381/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[6, 162, 33, 184, 67, 28],⟨areaIndex (3,4,8),true,(141179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[152, 39, 2, 23, 205, 202, 62],⟨areaIndex (0,5,7),true,(37397/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[153, 5, 23, 186, 206, 203, 63],⟨areaIndex (0,5,8),true,(119781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[154, 6, 24, 187, 157, 14],⟨areaIndex (1,3,8),false,(635857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[155, 7, 25, 188, 155],⟨areaIndex (1,8,9),false,(64797/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[0, 74, 6, 38, 72, 4, 174],⟨areaIndex (3,4,7),true,(24531/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[19, 167, 6, 45, 63, 174, 10],⟨areaIndex (3,7,8),true,(65697/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[155, 171, 175, 6, 34, 212, 211],⟨areaIndex (0,1,8),true,(32849/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[156, 172, 176, 7, 34, 33, 18],⟨areaIndex (0,2,8),true,(202907/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(202907/1000000)⟩, ⟨areaIndex (0,1,8),true,(32849/250000)⟩, ⟨areaIndex (3,7,8),true,(65697/500000)⟩,
   ⟨areaIndex (3,4,7),true,(24531/125000)⟩, ⟨areaIndex (1,8,9),false,(64797/100000)⟩, ⟨areaIndex (1,3,8),false,(635857/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(119781/1000000)⟩, ⟨areaIndex (0,5,7),true,(37397/200000)⟩, ⟨areaIndex (3,4,8),true,(141179/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(12381/100000)⟩, ⟨areaIndex (1,7,9),true,(57503/500000)⟩, ⟨areaIndex (1,2,8),true,(20573/100000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[157, 173, 177, 8, 212, 71, 7],⟨areaIndex (0,7,8),true,(152507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[158, 174, 178, 9, 212, 78, 71],⟨areaIndex (0,8,9),true,(362873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[159, 175, 179, 10, 178, 49, 172],⟨areaIndex (7,8,9),true,(20209/200000)⟩⟩, .regular ⟨.polynomial 46,[174, 0],⟨areaIndex (0,4,9),true,(140179/200000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 175],⟨areaIndex (1,3,4),true,(182811/250000)⟩⟩, .regular ⟨.polynomial 48,[176, 2],⟨areaIndex (1,4,9),true,(140179/200000)⟩⟩,
   .regular ⟨.polynomial 50,[6, 214, 191],⟨areaIndex (0,2,4),true,(388907/1000000)⟩⟩, .regular ⟨.polynomial 51,[48, 215, 15],⟨areaIndex (0,3,4),true,(204523/500000)⟩⟩,
   .regular ⟨.polynomial 52,[216, 7, 179],⟨areaIndex (0,4,7),true,(338507/1000000)⟩⟩, .regular ⟨.polynomial 53,[16, 212, 179],⟨areaIndex (0,5,9),true,(74597/200000)⟩⟩,
   .regular ⟨.polynomial 54,[21, 203, 195],⟨areaIndex (1,2,4),true,(39173/100000)⟩⟩, .regular ⟨.polynomial 56,[200, 197, 14],⟨areaIndex (2,3,4),true,(47781/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(47781/125000)⟩, ⟨areaIndex (1,2,4),true,(39173/100000)⟩, ⟨areaIndex (0,5,9),true,(74597/200000)⟩,
   ⟨areaIndex (0,4,7),true,(338507/1000000)⟩, ⟨areaIndex (0,3,4),true,(204523/500000)⟩, ⟨areaIndex (0,2,4),true,(388907/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(140179/200000)⟩, ⟨areaIndex (1,3,4),true,(182811/250000)⟩, ⟨areaIndex (0,4,9),true,(140179/200000)⟩,
   ⟨areaIndex (7,8,9),true,(20209/200000)⟩, ⟨areaIndex (0,8,9),true,(362873/1000000)⟩, ⟨areaIndex (0,7,8),true,(152507/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 59,[198, 21, 59],⟨areaIndex (2,4,9),true,(180167/500000)⟩⟩, .regular ⟨.polynomial 60,[196, 22, 10],⟨areaIndex (2,8,9),true,(63571/200000)⟩⟩,
   .regular ⟨.polynomial 1,[22, 191, 187],⟨areaIndex (3,4,5),true,(327179/1000000)⟩⟩, .regular ⟨.polynomial 61,[188, 186, 29],⟨areaIndex (4,5,7),true,(147297/500000)⟩⟩,
   .regular ⟨.polynomial 62,[189, 28, 54],⟨areaIndex (4,5,9),true,(195037/500000)⟩⟩, .regular ⟨.polynomial 75,[233, 227, 230, 10, 40],⟨areaIndex (0,2,5),true,(8113/50000)⟩⟩,
   .regular ⟨.polynomial 63,[54, 228, 231, 10, 41],⟨areaIndex (0,3,5),true,(49191/200000)⟩⟩, .regular ⟨.polynomial 76,[55, 72, 232, 14, 181],⟨areaIndex (0,1,4),true,(28707/250000)⟩⟩,
   .regular ⟨.polynomial 3,[9, 40, 219, 15, 180],⟨areaIndex (1,2,3),true,(127067/1000000)⟩⟩, .regular ⟨.polynomial 64,[2, 199, 232, 6, 45],⟨areaIndex (3,5,9),true,(168231/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[1, 200, 17, 210, 39],⟨areaIndex (1,3,9),true,(951/8000)⟩⟩, .regular ⟨.polynomial 5,[3, 8, 233, 18, 47],⟨areaIndex (1,4,5),true,(2431/15625)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(2431/15625)⟩, ⟨areaIndex (1,3,9),true,(951/8000)⟩, ⟨areaIndex (3,5,9),true,(168231/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(127067/1000000)⟩, ⟨areaIndex (0,1,4),true,(28707/250000)⟩, ⟨areaIndex (0,3,5),true,(49191/200000)⟩,
   ⟨areaIndex (0,2,5),true,(8113/50000)⟩, ⟨areaIndex (4,5,9),true,(195037/500000)⟩, ⟨areaIndex (4,5,7),true,(147297/500000)⟩,
   ⟨areaIndex (3,4,5),true,(327179/1000000)⟩, ⟨areaIndex (2,8,9),true,(63571/200000)⟩, ⟨areaIndex (2,4,9),true,(180167/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 66,[232, 71, 20, 195, 40],⟨areaIndex (4,8,9),true,(154023/1000000)⟩⟩, .regular ⟨.polynomial 67,[20, 196, 218, 28, 40],⟨areaIndex (3,4,8),true,(36021/250000)⟩⟩,
   .regular ⟨.polynomial 77,[15, 229, 13, 71, 225, 17, 186],⟨areaIndex (0,2,7),true,(65253/500000)⟩⟩, .regular ⟨.polynomial 68,[16, 25, 14, 28, 226, 235, 187],⟨areaIndex (0,2,8),true,(221561/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[238, 5, 11, 64, 18, 23, 195],⟨areaIndex (1,3,5),true,(92981/200000)⟩⟩, .regular ⟨.polynomial 12,[58, 225, 13, 8, 215, 0, 192],⟨areaIndex (2,5,7),true,(62183/500000)⟩⟩,
   .regular ⟨.polynomial 16,[200, 25, 206, 6, 8, 61, 190],⟨areaIndex (3,5,7),true,(153617/1000000)⟩⟩, .regular ⟨.polynomial 70,[67, 217, 227, 24, 243, 20, 48],⟨areaIndex (0,1,7),true,(38159/250000)⟩⟩,
   .regular ⟨.polynomial 78,[228, 19, 208, 21, 9, 218, 49],⟨areaIndex (1,7,9),true,(7539/62500)⟩⟩, .regular ⟨.polynomial 19,[64, 210, 204, 4, 226, 2, 190],⟨areaIndex (1,7,8),true,(150461/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[23, 210, 21, 230, 233, 37, 194],⟨areaIndex (2,3,7),true,(12327/125000)⟩⟩, .regular ⟨.polynomial 20,[245, 48, 25, 9, 31, 212, 56],⟨areaIndex (0,3,8),true,(3867/20000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(3867/20000)⟩, ⟨areaIndex (2,3,7),true,(12327/125000)⟩, ⟨areaIndex (1,7,8),true,(150461/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(7539/62500)⟩, ⟨areaIndex (0,1,7),true,(38159/250000)⟩, ⟨areaIndex (3,5,7),true,(153617/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(62183/500000)⟩, ⟨areaIndex (1,3,5),true,(92981/200000)⟩, ⟨areaIndex (0,2,8),true,(221561/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(65253/500000)⟩, ⟨areaIndex (3,4,8),true,(36021/250000)⟩, ⟨areaIndex (4,8,9),true,(154023/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 22,[72, 209, 31, 42, 16, 213, 60],⟨areaIndex (1,5,8),true,(18887/100000)⟩⟩, .regular ⟨.polynomial 71,[72, 210, 25, 43, 30, 214, 61],⟨areaIndex (2,5,8),true,(162547/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[216, 44, 34, 215, 249, 211, 62],⟨areaIndex (5,8,9),true,(75357/500000)⟩⟩, .regular ⟨.polynomial 80,[27, 209, 24, 48, 68, 215, 57],⟨areaIndex (4,7,9),true,(157301/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[35, 37, 71, 53, 236, 15, 44],⟨areaIndex (3,4,7),true,(200067/1000000)⟩⟩, .regular ⟨.polynomial 25,[9, 253, 237],⟨areaIndex (0,1,3),true,(84659/250000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 254, 7],⟨areaIndex (0,2,3),true,(161061/500000)⟩⟩, .regular ⟨.polynomial 27,[15, 251, 228],⟨areaIndex (0,2,4),true,(407561/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 252, 18],⟨areaIndex (0,3,4),true,(215217/500000)⟩⟩, .regular ⟨.polynomial 33,[238, 11, 216],⟨areaIndex (1,4,7),true,(336461/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[12, 13, 43],⟨areaIndex (1,8,9),true,(37213/100000)⟩⟩, .regular ⟨.polynomial 35,[12, 230, 49],⟨areaIndex (2,3,8),true,(32301/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(32301/100000)⟩, ⟨areaIndex (1,8,9),true,(37213/100000)⟩, ⟨areaIndex (1,4,7),true,(336461/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(215217/500000)⟩, ⟨areaIndex (0,2,4),true,(407561/1000000)⟩, ⟨areaIndex (0,2,3),true,(161061/500000)⟩,
   ⟨areaIndex (0,1,3),true,(84659/250000)⟩, ⟨areaIndex (3,4,7),true,(200067/1000000)⟩, ⟨areaIndex (4,7,9),true,(157301/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(75357/500000)⟩, ⟨areaIndex (2,5,8),true,(162547/1000000)⟩, ⟨areaIndex (1,5,8),true,(18887/100000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 36,[233, 10, 221],⟨areaIndex (2,4,5),true,(348547/1000000)⟩⟩, .regular ⟨.polynomial 37,[19, 58, 219],⟨areaIndex (2,5,9),true,(42647/125000)⟩⟩,
   .regular ⟨.polynomial 73,[24, 227, 223],⟨areaIndex (3,4,5),true,(82521/250000)⟩⟩, .regular ⟨.polynomial 38,[224, 26, 12],⟨areaIndex (4,5,9),true,(397737/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[7],⟨areaIndex (0,1,3),false,(284783/500000)⟩⟩, .regular ⟨.polynomial 39,[11],⟨areaIndex (0,3,4),false,(165341/250000)⟩⟩,
   .regular ⟨.polynomial 40,[49],⟨areaIndex (0,1,4),false,(67189/250000)⟩⟩, .regular ⟨.polynomial 40,[35],⟨areaIndex (1,3,4),false,(221293/250000)⟩⟩,
   .regular ⟨.polynomial 41,[4],⟨areaIndex (2,5,9),false,(602263/1000000)⟩⟩, .regular ⟨.polynomial 41,[7],⟨areaIndex (4,5,9),false,(82353/125000)⟩⟩,
   .support 42 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [269, 5] ⟨areaIndex (1,3,9),true,(123663/1000000)⟩, .regular ⟨.polynomial 74,[8],⟨areaIndex (2,3,5),false,(167479/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(167479/250000)⟩, ⟨areaIndex (1,3,9),true,(123663/1000000)⟩, ⟨areaIndex (4,5,9),false,(82353/125000)⟩,
   ⟨areaIndex (2,5,9),false,(602263/1000000)⟩, ⟨areaIndex (1,3,4),false,(221293/250000)⟩, ⟨areaIndex (0,1,4),false,(67189/250000)⟩,
   ⟨areaIndex (0,3,4),false,(165341/250000)⟩, ⟨areaIndex (0,1,3),false,(284783/500000)⟩, ⟨areaIndex (4,5,9),true,(397737/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(82521/250000)⟩, ⟨areaIndex (2,5,9),true,(42647/125000)⟩, ⟨areaIndex (2,4,5),true,(348547/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 45,[11],⟨areaIndex (2,3,4),false,(651453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[8, 257, 273, 29, 6, 7],⟨areaIndex (0,4,7),false,(48927/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[9, 258, 274, 30, 42, 6],⟨areaIndex (1,4,7),false,(577357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[10, 259, 275, 31, 276, 225],⟨areaIndex (1,5,7),false,(651631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[11, 260, 276, 32, 70, 27, 241],⟨areaIndex (5,7,8),true,(56513/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,5, false⟩,[3, 236, 64, 273, 278, 226, 1],⟨areaIndex (1,5,8),false,(121293/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[4, 237, 65, 274, 277, 244, 242],⟨areaIndex (3,8,9),true,(64177/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[5, 238, 66, 275, 63, 27],⟨areaIndex (4,8,9),true,(261/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[235, 0, 66, 276, 284, 57, 267],⟨areaIndex (1,2,8),true,(216163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,9, false⟩,[13, 28, 23, 265, 10, 63],⟨areaIndex (1,7,9),true,(30161/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[75, 72, 36, 266, 269, 258, 56],⟨areaIndex (2,7,9),true,(125887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,3, true⟩,[8, 242, 37, 264, 29, 17, 283],⟨areaIndex (0,3,8),false,(189387/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(189387/500000)⟩, ⟨areaIndex (2,7,9),true,(125887/1000000)⟩, ⟨areaIndex (1,7,9),true,(30161/250000)⟩,
   ⟨areaIndex (1,2,8),true,(216163/1000000)⟩, ⟨areaIndex (4,8,9),true,(261/1600)⟩, ⟨areaIndex (3,8,9),true,(64177/500000)⟩,
   ⟨areaIndex (1,5,8),false,(121293/250000)⟩, ⟨areaIndex (5,7,8),true,(56513/500000)⟩, ⟨areaIndex (1,5,7),false,(651631/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(577357/1000000)⟩, ⟨areaIndex (0,4,7),false,(48927/100000)⟩, ⟨areaIndex (2,3,4),false,(651453/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[9, 243, 38, 265, 67, 31],⟨areaIndex (3,4,8),true,(75007/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[233, 33, 3, 27, 286, 283, 63],⟨areaIndex (0,5,7),true,(198337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[234, 6, 27, 267, 54, 70],⟨areaIndex (0,4,8),true,(11729/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[235, 7, 28, 268, 288, 285, 65],⟨areaIndex (0,5,8),true,(30529/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[236, 8, 29, 269, 20, 17],⟨areaIndex (1,3,8),false,(618803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[237, 9, 30, 270, 237],⟨areaIndex (1,8,9),false,(31909/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[0, 75, 8, 44, 73, 5, 256],⟨areaIndex (3,4,7),true,(204833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[22, 249, 8, 49, 31, 256, 12],⟨areaIndex (3,7,8),true,(67909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[237, 253, 257, 7, 38, 60, 293],⟨areaIndex (0,1,8),true,(13559/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[238, 254, 258, 8, 38, 37, 63],⟨areaIndex (0,2,8),true,(28347/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[239, 255, 259, 9, 294, 73, 8],⟨areaIndex (0,7,8),true,(3183/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[240, 256, 260, 10, 294, 79, 73],⟨areaIndex (0,8,9),true,(185161/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(185161/500000)⟩, ⟨areaIndex (0,7,8),true,(3183/20000)⟩, ⟨areaIndex (0,2,8),true,(28347/125000)⟩,
   ⟨areaIndex (0,1,8),true,(13559/100000)⟩, ⟨areaIndex (3,7,8),true,(67909/500000)⟩, ⟨areaIndex (3,4,7),true,(204833/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(31909/50000)⟩, ⟨areaIndex (1,3,8),false,(618803/1000000)⟩, ⟨areaIndex (0,5,8),true,(30529/250000)⟩,
   ⟨areaIndex (0,4,8),true,(11729/125000)⟩, ⟨areaIndex (0,5,7),true,(198337/1000000)⟩, ⟨areaIndex (3,4,8),true,(75007/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[241, 257, 261, 11, 260, 44, 254],⟨areaIndex (7,8,9),true,(103239/1000000)⟩⟩, .regular ⟨.polynomial 46,[256, 0],⟨areaIndex (0,4,9),true,(703089/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 257],⟨areaIndex (1,3,4),true,(183917/250000)⟩⟩, .regular ⟨.polynomial 50,[5, 12, 272],⟨areaIndex (0,2,4),true,(51701/125000)⟩⟩,
   .regular ⟨.polynomial 52,[13, 5, 259],⟨areaIndex (0,4,7),true,(172991/500000)⟩⟩, .regular ⟨.polynomial 53,[15, 292, 259],⟨areaIndex (0,5,9),true,(384337/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[21, 283, 275],⟨areaIndex (1,2,4),true,(402163/1000000)⟩⟩, .regular ⟨.polynomial 56,[56, 277, 12],⟨areaIndex (2,3,4),true,(396449/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[278, 21, 52],⟨areaIndex (2,4,9),true,(94047/250000)⟩⟩, .regular ⟨.polynomial 60,[276, 22, 8],⟨areaIndex (2,8,9),true,(161063/500000)⟩⟩,
   .regular ⟨.polynomial 1,[21, 271, 267],⟨areaIndex (3,4,5),true,(168007/500000)⟩⟩, .regular ⟨.polynomial 61,[268, 266, 30],⟨areaIndex (4,5,7),true,(149513/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(149513/500000)⟩, ⟨areaIndex (3,4,5),true,(168007/500000)⟩, ⟨areaIndex (2,8,9),true,(161063/500000)⟩,
   ⟨areaIndex (2,4,9),true,(94047/250000)⟩, ⟨areaIndex (2,3,4),true,(396449/1000000)⟩, ⟨areaIndex (1,2,4),true,(402163/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(384337/1000000)⟩, ⟨areaIndex (0,4,7),true,(172991/500000)⟩, ⟨areaIndex (0,2,4),true,(51701/125000)⟩,
   ⟨areaIndex (1,3,4),true,(183917/250000)⟩, ⟨areaIndex (0,4,9),true,(703089/1000000)⟩, ⟨areaIndex (7,8,9),true,(103239/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 62,[269, 28, 57],⟨areaIndex (4,5,9),true,(406839/1000000)⟩⟩, .regular ⟨.polynomial 75,[313, 307, 310, 9, 42],⟨areaIndex (0,2,5),true,(87653/500000)⟩⟩,
   .regular ⟨.polynomial 76,[56, 74, 311, 11, 260],⟨areaIndex (0,1,4),true,(24461/200000)⟩⟩, .regular ⟨.polynomial 3,[8, 40, 298, 12, 259],⟨areaIndex (1,2,3),true,(132113/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[0, 278, 13, 288, 39],⟨areaIndex (1,3,9),true,(61941/500000)⟩⟩, .regular ⟨.polynomial 5,[2, 6, 311, 14, 47],⟨areaIndex (1,4,5),true,(165587/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[3, 34, 16, 295, 262],⟨areaIndex (0,4,8),true,(1491/15625)⟩⟩, .regular ⟨.polynomial 66,[0, 63, 17, 274, 41],⟨areaIndex (4,8,9),true,(164321/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[17, 275, 297, 25, 41],⟨areaIndex (3,4,8),true,(75747/500000)⟩⟩, .regular ⟨.polynomial 82,[59, 69, 276, 63, 298, 317, 51],⟨areaIndex (1,7,8),true,(7953/50000)⟩⟩,
   .regular ⟨.polynomial 77,[15, 309, 13, 74, 305, 17, 266],⟨areaIndex (0,2,7),true,(71003/500000)⟩⟩, .regular ⟨.polynomial 68,[16, 23, 14, 26, 306, 4, 267],⟨areaIndex (0,2,8),true,(23349/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(23349/100000)⟩, ⟨areaIndex (0,2,7),true,(71003/500000)⟩, ⟨areaIndex (1,7,8),true,(7953/50000)⟩,
   ⟨areaIndex (3,4,8),true,(75747/500000)⟩, ⟨areaIndex (4,8,9),true,(164321/1000000)⟩, ⟨areaIndex (0,4,8),true,(1491/15625)⟩,
   ⟨areaIndex (1,4,5),true,(165587/1000000)⟩, ⟨areaIndex (1,3,9),true,(61941/500000)⟩, ⟨areaIndex (1,2,3),true,(132113/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(24461/200000)⟩, ⟨areaIndex (0,2,5),true,(87653/500000)⟩, ⟨areaIndex (4,5,9),true,(406839/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 69,[318, 7, 11, 66, 18, 21, 275],⟨areaIndex (1,3,5),true,(490873/1000000)⟩⟩, .regular ⟨.polynomial 12,[60, 305, 13, 9, 295, 0, 53],⟨areaIndex (2,5,7),true,(132823/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[68, 296, 306, 22, 322, 19, 49],⟨areaIndex (0,1,7),true,(103/625)⟩⟩, .regular ⟨.polynomial 78,[307, 18, 287, 20, 10, 297, 50],⟨areaIndex (1,7,9),true,(161/1250)⟩⟩,
   .regular ⟨.polynomial 79,[21, 288, 19, 308, 311, 33, 272],⟨areaIndex (2,3,7),true,(51121/500000)⟩⟩, .regular ⟨.polynomial 20,[323, 46, 23, 8, 27, 290, 55],⟨areaIndex (0,3,8),true,(205743/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[60, 48, 72, 287, 15, 291, 27],⟨areaIndex (0,5,8),false,(377899/1000000)⟩⟩, .regular ⟨.polynomial 71,[72, 288, 23, 39, 27, 292, 61],⟨areaIndex (2,5,8),true,(88329/500000)⟩⟩,
   .regular ⟨.polynomial 23,[294, 40, 30, 293, 327, 289, 62],⟨areaIndex (5,8,9),true,(155271/1000000)⟩⟩, .regular ⟨.polynomial 80,[25, 287, 22, 46, 68, 293, 57],⟨areaIndex (4,7,9),true,(41641/250000)⟩⟩,
   .regular ⟨.polynomial 72,[31, 33, 72, 51, 314, 14, 40],⟨areaIndex (3,4,7),true,(105313/500000)⟩⟩, .regular ⟨.polynomial 25,[8, 331, 315],⟨areaIndex (0,1,3),true,(877/2500)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(877/2500)⟩, ⟨areaIndex (3,4,7),true,(105313/500000)⟩, ⟨areaIndex (4,7,9),true,(41641/250000)⟩,
   ⟨areaIndex (5,8,9),true,(155271/1000000)⟩, ⟨areaIndex (2,5,8),true,(88329/500000)⟩, ⟨areaIndex (0,5,8),false,(377899/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(205743/1000000)⟩, ⟨areaIndex (2,3,7),true,(51121/500000)⟩, ⟨areaIndex (1,7,9),true,(161/1250)⟩,
   ⟨areaIndex (0,1,7),true,(103/625)⟩, ⟨areaIndex (2,5,7),true,(132823/1000000)⟩, ⟨areaIndex (1,3,5),true,(490873/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 26,[13, 332, 7],⟨areaIndex (0,2,3),true,(10539/31250)⟩⟩, .regular ⟨.polynomial 27,[13, 18, 306],⟨areaIndex (0,2,4),true,(210957/500000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 19, 17],⟨areaIndex (0,3,4),true,(452661/1000000)⟩⟩, .regular ⟨.polynomial 83,[51, 8, 300],⟨areaIndex (0,3,5),false,(663673/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[21, 41, 295],⟨areaIndex (0,4,7),true,(173787/500000)⟩⟩, .regular ⟨.polynomial 33,[318, 19, 296],⟨areaIndex (1,4,7),true,(17253/50000)⟩⟩,
   .regular ⟨.polynomial 34,[20, 14, 41],⟨areaIndex (1,8,9),true,(391099/1000000)⟩⟩, .regular ⟨.polynomial 35,[14, 310, 47],⟨areaIndex (2,3,8),true,(16553/50000)⟩⟩,
   .regular ⟨.polynomial 36,[313, 12, 301],⟨areaIndex (2,4,5),true,(181329/500000)⟩⟩, .regular ⟨.polynomial 37,[19, 58, 299],⟨areaIndex (2,5,9),true,(35171/100000)⟩⟩,
   .regular ⟨.polynomial 38,[303, 26, 13],⟨areaIndex (4,5,9),true,(25787/62500)⟩⟩, .regular ⟨.polynomial 39,[8],⟨areaIndex (0,1,3),false,(547339/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(547339/1000000)⟩, ⟨areaIndex (4,5,9),true,(25787/62500)⟩, ⟨areaIndex (2,5,9),true,(35171/100000)⟩,
   ⟨areaIndex (2,4,5),true,(181329/500000)⟩, ⟨areaIndex (2,3,8),true,(16553/50000)⟩, ⟨areaIndex (1,8,9),true,(391099/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(17253/50000)⟩, ⟨areaIndex (0,4,7),true,(173787/500000)⟩, ⟨areaIndex (0,3,5),false,(663673/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(452661/1000000)⟩, ⟨areaIndex (0,2,4),true,(210957/500000)⟩, ⟨areaIndex (0,2,3),true,(10539/31250)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 39,[12],⟨areaIndex (0,3,4),false,(1623/2500)⟩⟩, .regular ⟨.polynomial 40,[46],⟨areaIndex (0,1,4),false,(66083/250000)⟩⟩,
   .regular ⟨.polynomial 40,[35],⟨areaIndex (1,3,4),false,(175539/200000)⟩⟩, .regular ⟨.polynomial 41,[4],⟨areaIndex (2,5,9),false,(36713/62500)⟩⟩,
   .regular ⟨.polynomial 41,[6],⟨areaIndex (4,5,9),false,(64829/100000)⟩⟩, .support 42 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [348, 5] ⟨areaIndex (1,3,9),true,(5189/40000)⟩,
   .regular ⟨.polynomial 45,[9],⟨areaIndex (2,3,4),false,(318671/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[7, 335, 351, 28, 5, 6],⟨areaIndex (0,4,7),false,(473499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[8, 336, 352, 29, 41, 5],⟨areaIndex (1,4,7),false,(558651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[9, 337, 353, 30, 354, 303],⟨areaIndex (1,5,7),false,(637883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,5, false⟩,[2, 313, 59, 39, 355, 303, 0],⟨areaIndex (1,5,8),false,(5901/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[3, 314, 60, 40, 354, 321, 319],⟨areaIndex (3,8,9),true,(32383/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(32383/250000)⟩, ⟨areaIndex (1,5,8),false,(5901/12500)⟩, ⟨areaIndex (1,5,7),false,(637883/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(558651/1000000)⟩, ⟨areaIndex (0,4,7),false,(473499/1000000)⟩, ⟨areaIndex (2,3,4),false,(318671/500000)⟩,
   ⟨areaIndex (1,3,9),true,(5189/40000)⟩, ⟨areaIndex (4,5,9),false,(64829/100000)⟩, ⟨areaIndex (2,5,9),false,(36713/62500)⟩,
   ⟨areaIndex (1,3,4),false,(175539/200000)⟩, ⟨areaIndex (0,1,4),false,(66083/250000)⟩, ⟨areaIndex (0,3,4),false,(1623/2500)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[4, 315, 61, 41, 58, 26],⟨areaIndex (4,8,9),true,(171661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[312, 0, 61, 42, 361, 54, 344],⟨areaIndex (1,2,8),true,(223081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[69, 66, 40, 342, 345, 334, 52],⟨areaIndex (2,7,9),true,(25487/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,3, true⟩,[6, 318, 41, 340, 27, 14, 359],⟨areaIndex (0,3,8),false,(89793/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[7, 319, 42, 341, 61, 29],⟨areaIndex (3,4,8),true,(157531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[309, 31, 37, 23, 362, 359, 59],⟨areaIndex (0,5,7),true,(205409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[310, 5, 23, 343, 51, 64],⟨areaIndex (0,4,8),true,(96591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[311, 6, 24, 344, 364, 361, 61],⟨areaIndex (0,5,8),true,(3853/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[312, 7, 25, 345, 17, 14],⟨areaIndex (1,3,8),false,(30223/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[313, 8, 26, 346, 313],⟨areaIndex (1,8,9),false,(157411/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[0, 69, 42, 48, 67, 5, 332],⟨areaIndex (3,4,7),true,(105787/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[19, 325, 8, 45, 27, 332, 11],⟨areaIndex (3,7,8),true,(2779/20000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(2779/20000)⟩, ⟨areaIndex (3,4,7),true,(105787/500000)⟩, ⟨areaIndex (1,8,9),false,(157411/250000)⟩,
   ⟨areaIndex (1,3,8),false,(30223/50000)⟩, ⟨areaIndex (0,5,8),true,(3853/31250)⟩, ⟨areaIndex (0,4,8),true,(96591/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(205409/1000000)⟩, ⟨areaIndex (3,4,8),true,(157531/1000000)⟩, ⟨areaIndex (0,3,8),false,(89793/250000)⟩,
   ⟨areaIndex (2,7,9),true,(25487/200000)⟩, ⟨areaIndex (1,2,8),true,(223081/1000000)⟩, ⟨areaIndex (4,8,9),true,(171661/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[313, 329, 333, 7, 36, 57, 369],⟨areaIndex (0,1,8),true,(138717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[314, 330, 334, 8, 36, 35, 59],⟨areaIndex (0,2,8),true,(120181/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[315, 331, 335, 9, 370, 33, 8],⟨areaIndex (0,7,8),true,(163857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[316, 332, 336, 10, 370, 73, 69],⟨areaIndex (0,8,9),true,(374943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[317, 333, 337, 11, 336, 42, 330],⟨areaIndex (7,8,9),true,(52357/500000)⟩⟩, .regular ⟨.polynomial 46,[332, 0],⟨areaIndex (0,4,9),true,(176141/250000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 333],⟨areaIndex (1,3,4),true,(1847/2500)⟩⟩, .regular ⟨.polynomial 50,[5, 12, 348],⟨areaIndex (0,2,4),true,(429953/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[50, 13, 15],⟨areaIndex (0,3,4),true,(91973/200000)⟩⟩, .regular ⟨.polynomial 52,[14, 6, 336],⟨areaIndex (0,4,7),true,(44181/125000)⟩⟩,
   .regular ⟨.polynomial 53,[16, 369, 336],⟨areaIndex (0,5,9),true,(391409/1000000)⟩⟩, .regular ⟨.polynomial 54,[21, 360, 352],⟨areaIndex (1,2,4),true,(409081/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(409081/1000000)⟩, ⟨areaIndex (0,5,9),true,(391409/1000000)⟩, ⟨areaIndex (0,4,7),true,(44181/125000)⟩,
   ⟨areaIndex (0,3,4),true,(91973/200000)⟩, ⟨areaIndex (0,2,4),true,(429953/1000000)⟩, ⟨areaIndex (1,3,4),true,(1847/2500)⟩,
   ⟨areaIndex (0,4,9),true,(176141/250000)⟩, ⟨areaIndex (7,8,9),true,(52357/500000)⟩, ⟨areaIndex (0,8,9),true,(374943/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(163857/1000000)⟩, ⟨areaIndex (0,2,8),true,(120181/500000)⟩, ⟨areaIndex (0,1,8),true,(138717/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 85,[364, 62, 12],⟨areaIndex (1,3,8),true,(39101/100000)⟩⟩, .regular ⟨.polynomial 56,[56, 355, 14],⟨areaIndex (2,3,4),true,(12713/31250)⟩⟩,
   .regular ⟨.polynomial 59,[356, 23, 52],⟨areaIndex (2,4,9),true,(386999/1000000)⟩⟩, .regular ⟨.polynomial 60,[354, 24, 10],⟨areaIndex (2,8,9),true,(325149/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[23, 349, 345],⟨areaIndex (3,4,5),true,(343531/1000000)⟩⟩, .regular ⟨.polynomial 62,[346, 28, 56],⟨areaIndex (4,5,9),true,(104983/250000)⟩⟩,
   .regular ⟨.polynomial 75,[390, 384, 387, 10, 40],⟨areaIndex (0,2,5),true,(18399/100000)⟩⟩, .regular ⟨.polynomial 63,[55, 385, 388, 10, 41],⟨areaIndex (0,3,5),true,(8913/31250)⟩⟩,
   .regular ⟨.polynomial 63,[42, 52, 389, 11, 56],⟨areaIndex (0,4,5),false,(94543/250000)⟩⟩, .regular ⟨.polynomial 76,[57, 75, 390, 14, 339],⟨areaIndex (0,1,4),true,(25611/200000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 5, 388, 15, 45],⟨areaIndex (1,4,5),true,(173597/1000000)⟩⟩, .regular ⟨.polynomial 81,[1, 34, 17, 372, 339],⟨areaIndex (0,4,8),true,(12231/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(12231/125000)⟩, ⟨areaIndex (1,4,5),true,(173597/1000000)⟩, ⟨areaIndex (0,1,4),true,(25611/200000)⟩,
   ⟨areaIndex (0,4,5),false,(94543/250000)⟩, ⟨areaIndex (0,3,5),true,(8913/31250)⟩, ⟨areaIndex (0,2,5),true,(18399/100000)⟩,
   ⟨areaIndex (4,5,9),true,(104983/250000)⟩, ⟨areaIndex (3,4,5),true,(343531/1000000)⟩, ⟨areaIndex (2,8,9),true,(325149/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(386999/1000000)⟩, ⟨areaIndex (2,3,4),true,(12713/31250)⟩, ⟨areaIndex (1,3,8),true,(39101/100000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 66,[0, 62, 18, 351, 40],⟨areaIndex (4,8,9),true,(172803/1000000)⟩⟩, .regular ⟨.polynomial 67,[18, 352, 374, 26, 40],⟨areaIndex (3,4,8),true,(158211/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[14, 68, 367, 62, 375, 61, 49],⟨areaIndex (1,2,8),true,(22821/100000)⟩⟩, .regular ⟨.polynomial 82,[57, 69, 354, 63, 376, 395, 50],⟨areaIndex (1,7,8),true,(172931/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[16, 387, 13, 73, 383, 18, 344],⟨areaIndex (0,2,7),true,(150611/1000000)⟩⟩, .regular ⟨.polynomial 87,[12, 388, 11, 397, 363, 35, 45],⟨areaIndex (3,5,9),true,(23787/125000)⟩⟩,
   .regular ⟨.polynomial 68,[18, 26, 15, 29, 385, 6, 346],⟨areaIndex (0,2,8),true,(241713/1000000)⟩⟩, .regular ⟨.polynomial 13,[358, 49, 26, 24, 6, 383, 34],⟨areaIndex (4,7,9),true,(43633/250000)⟩⟩,
   .regular ⟨.polynomial 16,[358, 25, 364, 9, 2, 62, 348],⟨areaIndex (3,5,7),true,(33661/200000)⟩⟩, .regular ⟨.polynomial 70,[69, 375, 385, 25, 401, 21, 50],⟨areaIndex (0,1,7),true,(86809/500000)⟩⟩,
   .regular ⟨.polynomial 78,[386, 19, 366, 22, 52, 376, 51],⟨areaIndex (1,7,9),true,(33773/250000)⟩⟩, .regular ⟨.polynomial 88,[15, 374, 368, 6, 39, 78, 43],⟨areaIndex (2,5,7),true,(29589/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(29589/200000)⟩, ⟨areaIndex (1,7,9),true,(33773/250000)⟩, ⟨areaIndex (0,1,7),true,(86809/500000)⟩,
   ⟨areaIndex (3,5,7),true,(33661/200000)⟩, ⟨areaIndex (4,7,9),true,(43633/250000)⟩, ⟨areaIndex (0,2,8),true,(241713/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(23787/125000)⟩, ⟨areaIndex (0,2,7),true,(150611/1000000)⟩, ⟨areaIndex (1,7,8),true,(172931/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(22821/100000)⟩, ⟨areaIndex (3,4,8),true,(158211/1000000)⟩, ⟨areaIndex (4,8,9),true,(172803/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 79,[24, 368, 21, 388, 391, 37, 352],⟨areaIndex (2,3,7),true,(104787/1000000)⟩⟩, .regular ⟨.polynomial 89,[15, 370, 403, 24, 406, 11, 45],⟨areaIndex (1,4,5),true,(87683/500000)⟩⟩,
   .regular ⟨.polynomial 20,[404, 50, 27, 12, 32, 371, 57],⟨areaIndex (0,3,8),true,(8607/40000)⟩⟩, .regular ⟨.polynomial 22,[75, 368, 32, 43, 17, 372, 62],⟨areaIndex (1,5,8),true,(20891/100000)⟩⟩,
   .regular ⟨.polynomial 71,[75, 369, 26, 44, 32, 373, 63],⟨areaIndex (2,5,8),true,(93583/500000)⟩⟩, .regular ⟨.polynomial 23,[375, 45, 35, 374, 408, 370, 64],⟨areaIndex (5,8,9),true,(158561/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[35, 37, 72, 54, 394, 17, 44],⟨areaIndex (3,4,7),true,(219377/1000000)⟩⟩, .regular ⟨.polynomial 25,[9, 411, 395],⟨areaIndex (0,1,3),true,(179809/500000)⟩⟩,
   .regular ⟨.polynomial 90,[66, 413, 23],⟨areaIndex (1,4,5),false,(8586/15625)⟩⟩, .regular ⟨.polynomial 26,[16, 413, 8],⟨areaIndex (0,2,3),true,(174199/500000)⟩⟩,
   .regular ⟨.polynomial 27,[15, 22, 387],⟨areaIndex (0,2,4),true,(432561/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 23, 21],⟨areaIndex (0,3,4),true,(235617/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(235617/500000)⟩, ⟨areaIndex (0,2,4),true,(432561/1000000)⟩, ⟨areaIndex (0,2,3),true,(174199/500000)⟩,
   ⟨areaIndex (1,4,5),false,(8586/15625)⟩, ⟨areaIndex (0,1,3),true,(179809/500000)⟩, ⟨areaIndex (3,4,7),true,(219377/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(158561/1000000)⟩, ⟨areaIndex (2,5,8),true,(93583/500000)⟩, ⟨areaIndex (1,5,8),true,(20891/100000)⟩,
   ⟨areaIndex (0,3,8),true,(8607/40000)⟩, ⟨areaIndex (1,4,5),true,(87683/500000)⟩, ⟨areaIndex (2,3,7),true,(104787/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 84,[24, 45, 375],⟨areaIndex (0,4,7),true,(70941/200000)⟩⟩, .regular ⟨.polynomial 30,[22, 398, 390],⟨areaIndex (1,2,4),true,(41421/100000)⟩⟩,
   .regular ⟨.polynomial 91,[53, 63, 383],⟨areaIndex (1,3,5),false,(49177/50000)⟩⟩, .regular ⟨.polynomial 33,[400, 23, 378],⟨areaIndex (1,4,7),true,(358931/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[24, 17, 47],⟨areaIndex (1,8,9),true,(412737/1000000)⟩⟩, .regular ⟨.polynomial 92,[16, 395, 10],⟨areaIndex (2,3,4),true,(104291/250000)⟩⟩,
   .regular ⟨.polynomial 93,[17, 18, 21],⟨areaIndex (2,3,5),true,(421037/1000000)⟩⟩, .regular ⟨.polynomial 35,[18, 394, 55],⟨areaIndex (2,3,8),true,(336737/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[397, 15, 385],⟨areaIndex (2,4,5),true,(186583/500000)⟩⟩, .regular ⟨.polynomial 37,[21, 66, 383],⟨areaIndex (2,5,9),true,(18419/50000)⟩⟩,
   .regular ⟨.polynomial 38,[387, 33, 16],⟨areaIndex (4,5,9),true,(106091/250000)⟩⟩, .regular ⟨.polynomial 39,[11],⟨areaIndex (0,1,3),false,(264383/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(264383/500000)⟩, ⟨areaIndex (4,5,9),true,(106091/250000)⟩, ⟨areaIndex (2,5,9),true,(18419/50000)⟩,
   ⟨areaIndex (2,4,5),true,(186583/500000)⟩, ⟨areaIndex (2,3,8),true,(336737/1000000)⟩, ⟨areaIndex (2,3,5),true,(421037/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(104291/250000)⟩, ⟨areaIndex (1,8,9),true,(412737/1000000)⟩, ⟨areaIndex (1,4,7),true,(358931/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(49177/50000)⟩, ⟨areaIndex (1,2,4),true,(41421/100000)⟩, ⟨areaIndex (0,4,7),true,(70941/200000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 39,[16],⟨areaIndex (0,3,4),false,(320191/500000)⟩⟩, .regular ⟨.polynomial 40,[54],⟨areaIndex (0,1,4),false,(653/2500)⟩⟩,
   .regular ⟨.polynomial 40,[40],⟨areaIndex (1,3,4),false,(174389/200000)⟩⟩, .regular ⟨.polynomial 41,[4],⟨areaIndex (2,5,9),false,(143909/250000)⟩⟩,
   .regular ⟨.polynomial 41,[6],⟨areaIndex (4,5,9),false,(31581/50000)⟩⟩, .support 42 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [432, 5] ⟨areaIndex (1,3,9),true,(134791/1000000)⟩,
   .support 44 ⟨areaIndex (0,1,3), areaIndex (1,3,8), areaIndex (0,1,8), (1023/1000)⟩ [22, 69] ⟨areaIndex (0,1,8),true,(14713/100000)⟩, .regular ⟨.polynomial 74,[12],⟨areaIndex (3,4,5),false,(578963/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[11],⟨areaIndex (2,3,4),false,(313417/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[9, 421, 437, 35, 9],⟨areaIndex (0,1,7),false,(171383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[10, 422, 438, 36, 8, 9],⟨areaIndex (0,4,7),false,(23053/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[11, 423, 439, 37, 49, 8],⟨areaIndex (1,4,7),false,(271353/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(271353/500000)⟩, ⟨areaIndex (0,4,7),false,(23053/50000)⟩, ⟨areaIndex (0,1,7),false,(171383/500000)⟩,
   ⟨areaIndex (2,3,4),false,(313417/500000)⟩, ⟨areaIndex (3,4,5),false,(578963/1000000)⟩, ⟨areaIndex (0,1,8),true,(14713/100000)⟩,
   ⟨areaIndex (1,3,9),true,(134791/1000000)⟩, ⟨areaIndex (4,5,9),false,(31581/50000)⟩, ⟨areaIndex (2,5,9),false,(143909/250000)⟩,
   ⟨areaIndex (1,3,4),false,(174389/200000)⟩, ⟨areaIndex (0,1,4),false,(653/2500)⟩, ⟨areaIndex (0,3,4),false,(320191/500000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[12, 424, 440, 38, 441, 21],⟨areaIndex (1,5,7),false,(621211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,1, true⟩,[2, 400, 70, 49, 11, 3],⟨areaIndex (0,1,8),false,(1529/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,5, false⟩,[3, 401, 71, 50, 443, 29, 1],⟨areaIndex (1,5,8),false,(90333/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[4, 402, 72, 51, 442, 409, 407],⟨areaIndex (3,8,9),true,(130517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[5, 403, 73, 52, 70, 44],⟨areaIndex (4,8,9),true,(44789/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[400, 0, 73, 53, 449, 27, 432],⟨areaIndex (1,2,8),true,(229837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[81, 78, 50, 430, 433, 422, 62],⟨areaIndex (2,7,9),true,(128717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,3, true⟩,[7, 406, 51, 428, 35, 18, 447],⟨areaIndex (0,3,8),false,(21459/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[8, 407, 52, 429, 73, 37],⟨areaIndex (3,4,8),true,(41049/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[397, 49, 46, 29, 450, 447, 70],⟨areaIndex (0,5,7),true,(212767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[398, 5, 29, 431, 60, 76],⟨areaIndex (0,4,8),true,(98921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[399, 6, 30, 432, 452, 449, 72],⟨areaIndex (0,5,8),true,(124031/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(124031/1000000)⟩, ⟨areaIndex (0,4,8),true,(98921/1000000)⟩, ⟨areaIndex (0,5,7),true,(212767/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(41049/250000)⟩, ⟨areaIndex (0,3,8),false,(21459/62500)⟩, ⟨areaIndex (2,7,9),true,(128717/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(229837/1000000)⟩, ⟨areaIndex (4,8,9),true,(44789/250000)⟩, ⟨areaIndex (3,8,9),true,(130517/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(90333/200000)⟩, ⟨areaIndex (0,1,8),false,(1529/6250)⟩, ⟨areaIndex (1,5,7),false,(621211/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[400, 7, 31, 433, 21, 18],⟨areaIndex (1,3,8),false,(592577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[401, 8, 32, 434, 401],⟨areaIndex (1,8,9),false,(622149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[22, 412, 7, 50, 30, 419, 10],⟨areaIndex (3,7,8),true,(7101/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[19, 416, 420, 6, 41, 40, 68],⟨areaIndex (0,2,8),true,(250327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[20, 417, 421, 7, 456, 39, 6],⟨areaIndex (0,7,8),true,(42251/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[21, 418, 422, 8, 456, 83, 78],⟨areaIndex (0,8,9),true,(189619/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[22, 419, 423, 9, 422, 58, 416],⟨areaIndex (7,8,9),true,(6631/62500)⟩⟩, .regular ⟨.polynomial 46,[418, 0],⟨areaIndex (0,4,9),true,(352973/500000)⟩⟩,
   .regular ⟨.polynomial 47,[5, 419],⟨areaIndex (1,3,4),true,(74187/100000)⟩⟩, .regular ⟨.polynomial 50,[5, 10, 434],⟨areaIndex (0,2,4),true,(55281/125000)⟩⟩,
   .regular ⟨.polynomial 51,[55, 11, 13],⟨areaIndex (0,3,4),true,(119573/250000)⟩⟩, .regular ⟨.polynomial 52,[12, 6, 422],⟨areaIndex (0,4,7),true,(14437/40000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(14437/40000)⟩, ⟨areaIndex (0,3,4),true,(119573/250000)⟩, ⟨areaIndex (0,2,4),true,(55281/125000)⟩,
   ⟨areaIndex (1,3,4),true,(74187/100000)⟩, ⟨areaIndex (0,4,9),true,(352973/500000)⟩, ⟨areaIndex (7,8,9),true,(6631/62500)⟩,
   ⟨areaIndex (0,8,9),true,(189619/500000)⟩, ⟨areaIndex (0,7,8),true,(42251/250000)⟩, ⟨areaIndex (0,2,8),true,(250327/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(7101/50000)⟩, ⟨areaIndex (1,8,9),false,(622149/1000000)⟩, ⟨areaIndex (1,3,8),false,(592577/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 53,[14, 455, 422],⟨areaIndex (0,5,9),true,(398767/1000000)⟩⟩, .regular ⟨.polynomial 54,[19, 446, 438],⟨areaIndex (1,2,4),true,(415837/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[450, 70, 11],⟨areaIndex (1,3,8),true,(407951/1000000)⟩⟩, .regular ⟨.polynomial 59,[441, 20, 67],⟨areaIndex (2,4,9),true,(396249/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[439, 21, 9],⟨areaIndex (2,8,9),true,(327813/1000000)⟩⟩, .regular ⟨.polynomial 75,[473, 467, 470, 7, 39],⟨areaIndex (0,2,5),true,(95287/500000)⟩⟩,
   .regular ⟨.polynomial 63,[58, 468, 471, 7, 40],⟨areaIndex (0,3,5),true,(298337/1000000)⟩⟩, .regular ⟨.polynomial 76,[59, 65, 472, 10, 52],⟨areaIndex (0,1,4),true,(33567/250000)⟩⟩,
   .regular ⟨.polynomial 81,[0, 27, 12, 453, 420],⟨areaIndex (0,4,8),true,(10031/100000)⟩⟩, .regular ⟨.polynomial 66,[0, 73, 13, 432, 34],⟨areaIndex (4,8,9),true,(180367/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[13, 433, 455, 63, 34],⟨areaIndex (3,4,8),true,(82361/500000)⟩⟩, .regular ⟨.polynomial 86,[9, 68, 448, 63, 456, 61, 46],⟨areaIndex (1,2,8),true,(242547/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(242547/1000000)⟩, ⟨areaIndex (3,4,8),true,(82361/500000)⟩, ⟨areaIndex (4,8,9),true,(180367/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(10031/100000)⟩, ⟨areaIndex (0,1,4),true,(33567/250000)⟩, ⟨areaIndex (0,3,5),true,(298337/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(95287/500000)⟩, ⟨areaIndex (2,8,9),true,(327813/1000000)⟩, ⟨areaIndex (2,4,9),true,(396249/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(407951/1000000)⟩, ⟨areaIndex (1,2,4),true,(415837/1000000)⟩, ⟨areaIndex (0,5,9),true,(398767/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 82,[56, 69, 435, 64, 457, 476, 47],⟨areaIndex (1,7,8),true,(5823/31250)⟩⟩, .regular ⟨.polynomial 77,[11, 468, 9, 75, 464, 13, 425],⟨areaIndex (0,2,7),true,(157703/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[12, 20, 10, 43, 465, 5, 426],⟨areaIndex (0,2,8),true,(251961/1000000)⟩⟩, .regular ⟨.polynomial 13,[438, 45, 20, 18, 5, 463, 26],⟨areaIndex (4,7,9),true,(182287/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[68, 454, 464, 18, 480, 14, 43],⟨areaIndex (0,1,7),true,(22583/125000)⟩⟩, .regular ⟨.polynomial 78,[465, 13, 445, 15, 47, 455, 44],⟨areaIndex (1,7,9),true,(140483/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[11, 453, 447, 4, 30, 77, 34],⟨areaIndex (2,5,7),true,(161379/1000000)⟩⟩, .regular ⟨.polynomial 94,[484, 28, 75, 483, 31, 467, 41],⟨areaIndex (3,5,7),true,(45139/250000)⟩⟩,
   .regular ⟨.polynomial 79,[18, 448, 16, 468, 471, 73, 432],⟨areaIndex (2,3,7),true,(107263/1000000)⟩⟩, .regular ⟨.polynomial 89,[13, 450, 483, 18, 486, 10, 37],⟨areaIndex (1,4,5),true,(38297/200000)⟩⟩,
   .regular ⟨.polynomial 20,[484, 42, 21, 11, 26, 451, 53],⟨areaIndex (0,3,8),true,(56789/250000)⟩⟩, .regular ⟨.polynomial 22,[75, 448, 26, 35, 15, 452, 58],⟨areaIndex (1,5,8),true,(53853/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(53853/250000)⟩, ⟨areaIndex (0,3,8),true,(56789/250000)⟩, ⟨areaIndex (1,4,5),true,(38297/200000)⟩,
   ⟨areaIndex (2,3,7),true,(107263/1000000)⟩, ⟨areaIndex (3,5,7),true,(45139/250000)⟩, ⟨areaIndex (2,5,7),true,(161379/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(140483/1000000)⟩, ⟨areaIndex (0,1,7),true,(22583/125000)⟩, ⟨areaIndex (4,7,9),true,(182287/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(251961/1000000)⟩, ⟨areaIndex (0,2,7),true,(157703/1000000)⟩, ⟨areaIndex (1,7,8),true,(5823/31250)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 71,[74, 449, 66, 36, 26, 453, 59],⟨areaIndex (2,5,8),true,(195619/1000000)⟩⟩, .regular ⟨.polynomial 23,[455, 37, 29, 454, 488, 450, 60],⟨areaIndex (5,8,9),true,(40263/250000)⟩⟩,
   .regular ⟨.polynomial 72,[29, 31, 70, 46, 474, 16, 36],⟨areaIndex (3,4,7),true,(228771/1000000)⟩⟩, .regular ⟨.polynomial 25,[10, 491, 475],⟨areaIndex (0,1,3),true,(45833/125000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 492, 7],⟨areaIndex (0,2,3),true,(178983/500000)⟩⟩, .regular ⟨.polynomial 27,[14, 20, 466],⟨areaIndex (0,2,4),true,(445271/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 21, 19],⟨areaIndex (0,3,4),true,(123047/250000)⟩⟩, .regular ⟨.polynomial 84,[22, 38, 454],⟨areaIndex (0,4,7),true,(181157/500000)⟩⟩,
   .regular ⟨.polynomial 30,[20, 477, 469],⟨areaIndex (1,2,4),true,(428547/1000000)⟩⟩, .regular ⟨.polynomial 91,[44, 54, 462],⟨areaIndex (1,3,5),false,(475621/500000)⟩⟩,
   .regular ⟨.polynomial 33,[479, 21, 457],⟨areaIndex (1,4,7),true,(23271/62500)⟩⟩, .regular ⟨.polynomial 34,[22, 17, 40],⟨areaIndex (1,8,9),true,(86583/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(86583/200000)⟩, ⟨areaIndex (1,4,7),true,(23271/62500)⟩, ⟨areaIndex (1,3,5),false,(475621/500000)⟩,
   ⟨areaIndex (1,2,4),true,(428547/1000000)⟩, ⟨areaIndex (0,4,7),true,(181157/500000)⟩, ⟨areaIndex (0,3,4),true,(123047/250000)⟩,
   ⟨areaIndex (0,2,4),true,(445271/1000000)⟩, ⟨areaIndex (0,2,3),true,(178983/500000)⟩, ⟨areaIndex (0,1,3),true,(45833/125000)⟩,
   ⟨areaIndex (3,4,7),true,(228771/1000000)⟩, ⟨areaIndex (5,8,9),true,(40263/250000)⟩, ⟨areaIndex (2,5,8),true,(195619/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 92,[15, 474, 9],⟨areaIndex (2,3,4),true,(214517/500000)⟩⟩, .regular ⟨.polynomial 93,[16, 18, 17],⟨areaIndex (2,3,5),true,(224599/500000)⟩⟩,
   .regular ⟨.polynomial 35,[17, 473, 47],⟨areaIndex (2,3,8),true,(342283/1000000)⟩⟩, .regular ⟨.polynomial 36,[476, 14, 464],⟨areaIndex (2,4,5),true,(381619/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[21, 57, 462],⟨areaIndex (2,5,9),true,(47887/125000)⟩⟩, .regular ⟨.polynomial 38,[466, 31, 15],⟨areaIndex (4,5,9),true,(434419/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[11],⟨areaIndex (0,1,3),false,(126953/250000)⟩⟩, .regular ⟨.polynomial 39,[15],⟨areaIndex (0,3,4),false,(79167/125000)⟩⟩,
   .regular ⟨.polynomial 40,[47],⟨areaIndex (0,1,4),false,(25813/100000)⟩⟩, .regular ⟨.polynomial 40,[37],⟨areaIndex (1,3,4),false,(216433/250000)⟩⟩,
   .regular ⟨.polynomial 41,[4],⟨areaIndex (2,5,9),false,(565581/1000000)⟩⟩, .regular ⟨.polynomial 41,[6],⟨areaIndex (4,5,9),false,(77113/125000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(77113/125000)⟩, ⟨areaIndex (2,5,9),false,(565581/1000000)⟩, ⟨areaIndex (1,3,4),false,(216433/250000)⟩,
   ⟨areaIndex (0,1,4),false,(25813/100000)⟩, ⟨areaIndex (0,3,4),false,(79167/125000)⟩, ⟨areaIndex (0,1,3),false,(126953/250000)⟩,
   ⟨areaIndex (4,5,9),true,(434419/1000000)⟩, ⟨areaIndex (2,5,9),true,(47887/125000)⟩, ⟨areaIndex (2,4,5),true,(381619/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(342283/1000000)⟩, ⟨areaIndex (2,3,5),true,(224599/500000)⟩, ⟨areaIndex (2,3,4),true,(214517/500000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.support 42 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [511, 5] ⟨areaIndex (1,3,9),true,(28101/200000)⟩, .support 44 ⟨areaIndex (0,1,3), areaIndex (1,3,8), areaIndex (0,1,8), (1023/1000)⟩ [21, 60] ⟨areaIndex (0,1,8),true,(4821/31250)⟩,
   .regular ⟨.polynomial 74,[12],⟨areaIndex (3,4,5),false,(275401/500000)⟩⟩, .regular ⟨.polynomial 45,[14],⟨areaIndex (2,4,5),false,(285483/500000)⟩⟩,
   .regular ⟨.polynomial 45,[12],⟨areaIndex (2,3,4),false,(618381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[10, 501, 517, 36, 10],⟨areaIndex (0,1,7),false,(80453/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[11, 502, 518, 37, 9, 10],⟨areaIndex (0,4,7),false,(448633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[12, 503, 519, 38, 47, 9],⟨areaIndex (1,4,7),false,(104809/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[13, 504, 520, 39, 68, 32, 485],⟨areaIndex (5,7,8),true,(121101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,1, true⟩,[2, 480, 64, 48, 12, 3],⟨areaIndex (0,1,8),false,(28889/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[3, 481, 65, 49, 521, 488, 486],⟨areaIndex (3,8,9),true,(131557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[4, 482, 66, 50, 63, 43],⟨areaIndex (4,8,9),true,(187097/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(187097/1000000)⟩, ⟨areaIndex (3,8,9),true,(131557/1000000)⟩, ⟨areaIndex (0,1,8),false,(28889/125000)⟩,
   ⟨areaIndex (5,7,8),true,(121101/1000000)⟩, ⟨areaIndex (1,4,7),false,(104809/200000)⟩, ⟨areaIndex (0,4,7),false,(448633/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(80453/250000)⟩, ⟨areaIndex (2,3,4),false,(618381/1000000)⟩, ⟨areaIndex (2,4,5),false,(285483/500000)⟩,
   ⟨areaIndex (3,4,5),false,(275401/500000)⟩, ⟨areaIndex (0,1,8),true,(4821/31250)⟩, ⟨areaIndex (1,3,9),true,(28101/200000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[71, 69, 47, 508, 511, 500, 55],⟨areaIndex (2,7,9),true,(129851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,3, true⟩,[5, 484, 48, 506, 33, 17, 525],⟨areaIndex (0,3,8),false,(326971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[6, 485, 49, 507, 65, 35],⟨areaIndex (3,4,8),true,(34451/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[475, 47, 45, 28, 528, 525, 62],⟨areaIndex (0,5,7),true,(220303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[476, 4, 28, 509, 56, 68],⟨areaIndex (0,4,8),true,(50751/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[477, 5, 29, 510, 530, 527, 64],⟨areaIndex (0,5,8),true,(124797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[478, 6, 30, 511, 20, 17],⟨areaIndex (1,3,8),false,(579973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[479, 7, 31, 512, 479],⟨areaIndex (1,8,9),false,(9597/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[21, 490, 7, 49, 29, 497, 9],⟨areaIndex (3,7,8),true,(144991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[18, 494, 498, 6, 40, 39, 63],⟨areaIndex (0,2,8),true,(261841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[19, 495, 499, 7, 534, 38, 6],⟨areaIndex (0,7,8),true,(44571/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[20, 496, 500, 8, 534, 75, 70],⟨areaIndex (0,8,9),true,(194271/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(194271/500000)⟩, ⟨areaIndex (0,7,8),true,(44571/250000)⟩, ⟨areaIndex (0,2,8),true,(261841/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(144991/1000000)⟩, ⟨areaIndex (1,8,9),false,(9597/15625)⟩, ⟨areaIndex (1,3,8),false,(579973/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(124797/1000000)⟩, ⟨areaIndex (0,4,8),true,(50751/500000)⟩, ⟨areaIndex (0,5,7),true,(220303/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(34451/200000)⟩, ⟨areaIndex (0,3,8),false,(326971/1000000)⟩, ⟨areaIndex (2,7,9),true,(129851/1000000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[21, 497, 501, 9, 500, 56, 494],⟨areaIndex (7,8,9),true,(4323/40000)⟩⟩, .regular ⟨.polynomial 46,[496, 0],⟨areaIndex (0,4,9),true,(28317/40000)⟩⟩,
   .regular ⟨.polynomial 47,[5, 497],⟨areaIndex (1,3,4),true,(744841/1000000)⟩⟩, .regular ⟨.polynomial 50,[5, 10, 512],⟨areaIndex (0,2,4),true,(456343/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[53, 11, 13],⟨areaIndex (0,3,4),true,(500913/1000000)⟩⟩, .regular ⟨.polynomial 52,[12, 6, 500],⟨areaIndex (0,4,7),true,(186393/500000)⟩⟩,
   .regular ⟨.polynomial 52,[23, 13, 501],⟨areaIndex (0,7,8),false,(254131/1000000)⟩⟩, .regular ⟨.polynomial 53,[15, 534, 501],⟨areaIndex (0,5,9),true,(406303/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[528, 67, 11],⟨areaIndex (1,3,8),true,(424327/1000000)⟩⟩, .regular ⟨.polynomial 59,[519, 20, 65],⟨areaIndex (2,4,9),true,(202569/500000)⟩⟩,
   .regular ⟨.polynomial 60,[517, 21, 9],⟨areaIndex (2,8,9),true,(165463/500000)⟩⟩, .regular ⟨.polynomial 63,[55, 545, 548, 6, 38],⟨areaIndex (0,3,5),true,(312573/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(312573/1000000)⟩, ⟨areaIndex (2,8,9),true,(165463/500000)⟩, ⟨areaIndex (2,4,9),true,(202569/500000)⟩,
   ⟨areaIndex (1,3,8),true,(424327/1000000)⟩, ⟨areaIndex (0,5,9),true,(406303/1000000)⟩, ⟨areaIndex (0,7,8),false,(254131/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(186393/500000)⟩, ⟨areaIndex (0,3,4),true,(500913/1000000)⟩, ⟨areaIndex (0,2,4),true,(456343/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(744841/1000000)⟩, ⟨areaIndex (0,4,9),true,(28317/40000)⟩, ⟨areaIndex (7,8,9),true,(4323/40000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 76,[56, 62, 549, 9, 50],⟨areaIndex (0,1,4),true,(14663/100000)⟩⟩, .regular ⟨.polynomial 81,[0, 25, 11, 530, 497],⟨areaIndex (0,4,8),true,(52147/500000)⟩⟩,
   .regular ⟨.polynomial 66,[0, 70, 12, 509, 31],⟨areaIndex (4,8,9),true,(94563/500000)⟩⟩, .regular ⟨.polynomial 67,[12, 510, 532, 60, 31],⟨areaIndex (3,4,8),true,(86391/500000)⟩⟩,
   .regular ⟨.polynomial 95,[71, 72, 543, 53, 33],⟨areaIndex (1,7,9),true,(15059/100000)⟩⟩, .regular ⟨.polynomial 96,[11, 16, 544, 512, 10],⟨areaIndex (4,7,9),true,(192569/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[40, 3, 18, 535, 22],⟨areaIndex (0,4,8),true,(53167/500000)⟩⟩, .regular ⟨.polynomial 98,[0, 34, 25, 514, 12],⟨areaIndex (4,5,8),true,(96341/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[59, 69, 529, 64, 537, 63, 48],⟨areaIndex (1,2,8),true,(26011/100000)⟩⟩, .regular ⟨.polynomial 82,[58, 70, 516, 65, 538, 557, 49],⟨areaIndex (1,7,8),true,(201041/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[61, 549, 12, 77, 545, 16, 506],⟨areaIndex (0,2,7),true,(20647/125000)⟩⟩, .regular ⟨.polynomial 70,[67, 533, 543, 19, 559, 62, 42],⟨areaIndex (0,1,7),true,(2941/15625)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(2941/15625)⟩, ⟨areaIndex (0,2,7),true,(20647/125000)⟩, ⟨areaIndex (1,7,8),true,(201041/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(26011/100000)⟩, ⟨areaIndex (4,5,8),true,(96341/1000000)⟩, ⟨areaIndex (0,4,8),true,(53167/500000)⟩,
   ⟨areaIndex (4,7,9),true,(192569/1000000)⟩, ⟨areaIndex (1,7,9),true,(15059/100000)⟩, ⟨areaIndex (3,4,8),true,(86391/500000)⟩,
   ⟨areaIndex (4,8,9),true,(94563/500000)⟩, ⟨areaIndex (0,4,8),true,(52147/500000)⟩, ⟨areaIndex (0,1,4),true,(14663/100000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 99,[34, 44, 12, 533, 525, 20, 59],⟨areaIndex (0,5,8),false,(16779/62500)⟩⟩, .regular ⟨.polynomial 88,[13, 532, 526, 2, 31, 76, 35],⟨areaIndex (2,5,7),true,(7073/40000)⟩⟩,
   .regular ⟨.polynomial 94,[563, 29, 74, 562, 32, 546, 40],⟨areaIndex (3,5,7),true,(39049/200000)⟩⟩, .regular ⟨.polynomial 100,[6, 527, 16, 547, 550, 30, 31],⟨areaIndex (2,3,7),true,(22289/200000)⟩⟩,
   .regular ⟨.polynomial 89,[15, 529, 562, 19, 565, 12, 38],⟨areaIndex (1,4,5),true,(10577/50000)⟩⟩, .regular ⟨.polynomial 20,[563, 42, 21, 13, 27, 530, 39],⟨areaIndex (4,5,9),true,(113369/250000)⟩⟩,
   .regular ⟨.polynomial 20,[564, 43, 22, 14, 28, 531, 54],⟨areaIndex (0,3,8),true,(240351/1000000)⟩⟩, .regular ⟨.polynomial 25,[7, 567, 551],⟨areaIndex (0,1,3),true,(23389/62500)⟩⟩,
   .regular ⟨.polynomial 28,[1, 13, 16],⟨areaIndex (0,3,4),true,(519467/1000000)⟩⟩, .regular ⟨.polynomial 83,[43, 8, 534],⟨areaIndex (0,3,5),false,(100487/200000)⟩⟩,
   .regular ⟨.polynomial 84,[15, 35, 529],⟨areaIndex (0,4,7),true,(188809/500000)⟩⟩, .regular ⟨.polynomial 33,[552, 13, 530],⟨areaIndex (1,4,7),true,(387041/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(387041/1000000)⟩, ⟨areaIndex (0,4,7),true,(188809/500000)⟩, ⟨areaIndex (0,3,5),false,(100487/200000)⟩,
   ⟨areaIndex (0,3,4),true,(519467/1000000)⟩, ⟨areaIndex (0,1,3),true,(23389/62500)⟩, ⟨areaIndex (0,3,8),true,(240351/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(113369/250000)⟩, ⟨areaIndex (1,4,5),true,(10577/50000)⟩, ⟨areaIndex (2,3,7),true,(22289/200000)⟩,
   ⟨areaIndex (3,5,7),true,(39049/200000)⟩, ⟨areaIndex (2,5,7),true,(7073/40000)⟩, ⟨areaIndex (0,5,8),false,(16779/62500)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 34,[14, 19, 35],⟨areaIndex (1,8,9),true,(229853/500000)⟩⟩, .regular ⟨.polynomial 93,[9, 11, 10],⟨areaIndex (2,3,5),true,(96703/200000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 545, 41],⟨areaIndex (2,3,8),true,(87359/250000)⟩⟩, .regular ⟨.polynomial 37,[13, 50, 533],⟨areaIndex (2,5,9),true,(99919/250000)⟩⟩,
   .regular ⟨.polynomial 101,[20, 535, 55],⟨areaIndex (4,5,7),true,(155221/500000)⟩⟩, .regular ⟨.polynomial 39,[8],⟨areaIndex (0,1,3),false,(480533/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[10],⟨areaIndex (0,3,4),false,(39111/62500)⟩⟩, .regular ⟨.polynomial 40,[40],⟨areaIndex (0,1,4),false,(255159/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[31],⟨areaIndex (1,3,4),false,(85337/100000)⟩⟩, .regular ⟨.polynomial 41,[15],⟨areaIndex (2,5,9),false,(136631/250000)⟩⟩,
   .regular ⟨.polynomial 41,[6],⟨areaIndex (4,5,9),false,(150081/250000)⟩⟩, .support 44 ⟨areaIndex (0,1,3), areaIndex (1,3,8), areaIndex (0,1,8), (1023/1000)⟩ [15, 52] ⟨areaIndex (0,1,8),true,(162063/1000000)⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(162063/1000000)⟩, ⟨areaIndex (4,5,9),false,(150081/250000)⟩, ⟨areaIndex (2,5,9),false,(136631/250000)⟩,
   ⟨areaIndex (1,3,4),false,(85337/100000)⟩, ⟨areaIndex (0,1,4),false,(255159/1000000)⟩, ⟨areaIndex (0,3,4),false,(39111/62500)⟩,
   ⟨areaIndex (0,1,3),false,(480533/1000000)⟩, ⟨areaIndex (4,5,7),true,(155221/500000)⟩, ⟨areaIndex (2,5,9),true,(99919/250000)⟩,
   ⟨areaIndex (2,3,8),true,(87359/250000)⟩, ⟨areaIndex (2,3,5),true,(96703/200000)⟩, ⟨areaIndex (1,8,9),true,(229853/500000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 74,[10],⟨areaIndex (3,4,5),false,(103297/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[7, 569, 585, 25, 5, 6],⟨areaIndex (0,4,7),false,(432939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[8, 570, 586, 26, 37, 5],⟨areaIndex (1,4,7),false,(247339/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[9, 571, 587, 27, 18, 48],⟨areaIndex (3,4,7),true,(244687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[2, 547, 53, 33, 587, 554, 552],⟨areaIndex (3,8,9),true,(66477/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[3, 548, 54, 34, 51, 35],⟨areaIndex (4,8,9),true,(99683/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[59, 57, 32, 574, 577, 566, 43],⟨areaIndex (2,7,9),true,(131151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,3, true⟩,[4, 550, 33, 572, 23, 12, 591],⟨areaIndex (0,3,8),false,(60529/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[5, 551, 34, 573, 53, 4],⟨areaIndex (3,4,8),true,(11627/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,5, false⟩,[6, 552, 35, 574, 28, 16],⟨areaIndex (4,5,8),true,(98133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[542, 40, 41, 22, 595, 592, 50],⟨areaIndex (0,5,7),true,(14287/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[543, 5, 22, 576, 596, 593, 51],⟨areaIndex (0,5,8),true,(6279/50000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(6279/50000)⟩, ⟨areaIndex (0,5,7),true,(14287/62500)⟩, ⟨areaIndex (4,5,8),true,(98133/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(11627/62500)⟩, ⟨areaIndex (0,3,8),false,(60529/200000)⟩, ⟨areaIndex (2,7,9),true,(131151/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(99683/500000)⟩, ⟨areaIndex (3,8,9),true,(66477/500000)⟩, ⟨areaIndex (3,4,7),true,(244687/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(247339/500000)⟩, ⟨areaIndex (0,4,7),false,(432939/1000000)⟩, ⟨areaIndex (3,4,5),false,(103297/200000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[544, 6, 23, 577, 544],⟨areaIndex (1,8,9),false,(601939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[15, 555, 6, 35, 22, 562, 8],⟨areaIndex (3,7,8),true,(149563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[13, 4, 563, 5, 598, 27, 3],⟨areaIndex (0,7,8),true,(193087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[14, 5, 564, 6, 598, 61, 55],⟨areaIndex (0,8,9),true,(201043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[15, 6, 565, 7, 564, 46, 558],⟨areaIndex (7,8,9),true,(6933/62500)⟩⟩, .regular ⟨.polynomial 46,[560, 0],⟨areaIndex (0,4,9),true,(355389/500000)⟩⟩,
   .regular ⟨.polynomial 47,[4, 561],⟨areaIndex (1,3,4),true,(749413/1000000)⟩⟩, .regular ⟨.polynomial 51,[36, 48, 10],⟨areaIndex (0,3,4),true,(532717/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[49, 5, 563],⟨areaIndex (0,4,7),true,(392421/1000000)⟩⟩, .regular ⟨.polynomial 53,[10, 596, 563],⟨areaIndex (0,5,9),true,(6478/15625)⟩⟩,
   .regular ⟨.polynomial 63,[38, 604, 607, 2, 36],⟨areaIndex (0,1,4),true,(167873/1000000)⟩⟩, .regular ⟨.polynomial 102,[3, 591, 607, 4, 29],⟨areaIndex (3,4,7),true,(248137/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(248137/1000000)⟩, ⟨areaIndex (0,1,4),true,(167873/1000000)⟩, ⟨areaIndex (0,5,9),true,(6478/15625)⟩,
   ⟨areaIndex (0,4,7),true,(392421/1000000)⟩, ⟨areaIndex (0,3,4),true,(532717/1000000)⟩, ⟨areaIndex (1,3,4),true,(749413/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(355389/500000)⟩, ⟨areaIndex (7,8,9),true,(6933/62500)⟩, ⟨areaIndex (0,8,9),true,(201043/500000)⟩,
   ⟨areaIndex (0,7,8),true,(193087/1000000)⟩, ⟨areaIndex (3,7,8),true,(149563/1000000)⟩, ⟨areaIndex (1,8,9),false,(601939/1000000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 81,[1, 18, 6, 589, 556],⟨areaIndex (0,4,8),true,(55669/500000)⟩⟩, .regular ⟨.polynomial 66,[0, 55, 7, 568, 23],⟨areaIndex (4,8,9),true,(40441/200000)⟩⟩,
   .regular ⟨.polynomial 67,[7, 569, 591, 2, 23],⟨areaIndex (3,4,8),true,(9377/50000)⟩⟩, .regular ⟨.polynomial 97,[27, 1, 11, 592, 14],⟨areaIndex (0,4,8),true,(116563/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[16, 23, 12, 577, 20],⟨areaIndex (5,8,9),true,(7149/40000)⟩⟩, .regular ⟨.polynomial 20,[611, 24, 7, 2, 11, 578, 30],⟨areaIndex (0,3,8),true,(10409/40000)⟩⟩,
   .regular ⟨.polynomial 20,[31, 22, 612, 25, 12, 579, 8],⟨areaIndex (3,4,8),false,(248963/1000000)⟩⟩, .regular ⟨.polynomial 21,[47, 574, 599, 3, 615, 596, 0],⟨areaIndex (0,1,7),true,(218073/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[11, 3, 575, 10, 4, 574, 33],⟨areaIndex (0,7,8),true,(199113/1000000)⟩⟩, .regular ⟨.polynomial 25,[1, 617, 601],⟨areaIndex (0,1,3),true,(404073/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 6, 7],⟨areaIndex (0,3,4),true,(70541/125000)⟩⟩, .regular ⟨.polynomial 84,[7, 2, 578],⟨areaIndex (0,4,7),true,(102169/250000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(102169/250000)⟩, ⟨areaIndex (0,3,4),true,(70541/125000)⟩, ⟨areaIndex (0,1,3),true,(404073/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(199113/1000000)⟩, ⟨areaIndex (0,1,7),true,(218073/1000000)⟩, ⟨areaIndex (3,4,8),false,(248963/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(10409/40000)⟩, ⟨areaIndex (5,8,9),true,(7149/40000)⟩, ⟨areaIndex (0,4,8),true,(116563/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(9377/50000)⟩, ⟨areaIndex (4,8,9),true,(40441/200000)⟩, ⟨areaIndex (0,4,8),true,(55669/500000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 39,[1],⟨areaIndex (0,1,3),false,(54459/125000)⟩⟩, .regular ⟨.polynomial 39,[3],⟨areaIndex (0,3,4),false,(595927/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[19],⟨areaIndex (0,1,4),false,(250587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[2, 607, 623, 7, 0, 1],⟨areaIndex (0,4,7),false,(197501/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(197501/500000)⟩, ⟨areaIndex (0,1,4),false,(250587/1000000)⟩, ⟨areaIndex (0,3,4),false,(595927/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(54459/125000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  exact false_of_endpoints (l := 4) (u := 0)
    (index := areaIndex (0,4,7)) (low := (102169/250000))
    (high := (197501/500000)) hb48
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpmmmpStage0
