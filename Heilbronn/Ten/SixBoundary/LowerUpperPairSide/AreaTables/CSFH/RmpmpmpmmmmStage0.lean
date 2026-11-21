module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmpmpmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpmmmmStage0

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
   Bracket.fact (5,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(188327795891/250000000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,9),false,(187174097/250000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(285841/500000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(251579240217/500000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,1,3),false,(2272654373/3125000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(187508958763/1000000000000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(7002413519/25000000000)⟩,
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (251579240217/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (2272654373/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (187508958763/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (7002413519/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (3,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (4,5,9) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (4,5,9) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,5,7,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,0,1,4,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,0,1,4,5⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨9,1,4,5,7⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨9,4,5,7,8⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 3 5 1 2 4 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 3 5 1 4 7 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 3 7 0 4 5 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 3 8 0 4 5 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 4 8 0 1 3 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 5 9 0 2 4 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 7 8 1 3 4 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 8 9 1 3 4 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,1,3,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,2,4,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,3,4,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,4,5,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,7,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (1,2,4,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,4,5,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,4,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (1,7,8,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (2,4,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (3,4,5,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (3,5,7,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def terms40 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms47 : SignedPoly := [((1),[(0,5,9),(2,5,9)]), ((1023/1000),[(0,5,9)]), ((1023/1000),[(0,2,5)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms48 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation49 : Relation := .fan (0,1,3) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (0,2,4) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,4,7) 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .fan (1,2,4) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (2,4,9) 7

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (2,8,9) 7

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (4,5,7) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (5,8,9) 7

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨4,0,1,3,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨4,1,3,5,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨9,1,2,5,8⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 0 7 1 2 4 9

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 1 7 0 4 5 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 1 8 3 4 5 9

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 3 7 0 1 4 5

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 3 7 1 2 4 9

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 5 7 1 2 4 9

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 5 9 0 1 3 4

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 7 8 0 2 5 9

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 7 8 1 2 5 9

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (0,2,3,7)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (0,3,4,9)

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (0,4,8,9)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (1,3,4,9)

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .affine (2,3,7,8)

def clause80 : Clause := [(relation80.index facts false).getD []]

def terms81 : SignedPoly := [((-1),[(0,1,3),(0,3,9)]), ((-1023/1000),[(0,1,3)]), ((1023/1000),[(0,1,9)])]

def clause81 : Clause := [(terms81.index facts).getD []]

theorem clause81_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause81).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms81 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms81,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms82 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause82 : Clause := [(terms82.index facts).getD []]

theorem clause82_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause82).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms82 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms82,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms83 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause83 : Clause := [(terms83.index facts).getD []]

theorem clause83_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause83).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms83 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms83,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation84 : Relation := .fan (0,2,3) 7

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨1,0,4,5,9⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨3,0,1,4,9⟩

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .six 0 3 5 7 8 9

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .six 3 7 0 1 4 9

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .six 4 8 0 1 5 9

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .six 5 9 0 1 3 7

def clause95 : Clause := [(relation95.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   clause40_holds S hbox hs,
   clause41_holds S hbox hs,
   clause42_holds S hbox hs,
   clause43_holds S hbox hs,
   clause44_holds S hbox hs,
   clause45_holds S hbox hs,
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   clause81_holds S hs,
   clause82_holds S hs,
   clause83_holds S hs,
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 48, 15],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 38, 16],⟨areaIndex (1,8,9),false,(141661/200000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 25, 21],⟨areaIndex (3,4,8),false,(79607/200000)⟩⟩, .regular ⟨.polynomial 3,[3, 19, 17],⟨areaIndex (4,5,7),false,(35457/62500)⟩⟩,
   .regular ⟨.polynomial 4,[4, 23, 19],⟨areaIndex (5,8,9),false,(35457/62500)⟩⟩, .regular ⟨.polynomial 5,[62, 41, 60, 48, 12],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩,
   .regular ⟨.polynomial 6,[50, 45, 49, 48, 9],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 7,[59, 47, 58, 49, 18],⟨areaIndex (3,4,7),true,(62213/500000)⟩⟩,
   .regular ⟨.polynomial 8,[63, 26, 58, 44, 16],⟨areaIndex (1,4,5),true,(156673/1000000)⟩⟩, .regular ⟨.polynomial 9,[51, 39, 46, 43, 16],⟨areaIndex (3,4,8),true,(116627/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[29, 26, 28, 27, 6],⟨areaIndex (4,8,9),true,(129013/1000000)⟩⟩, .regular ⟨.polynomial 11,[65, 29, 61, 46, 15],⟨areaIndex (0,5,9),true,(143401/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(143401/1000000)⟩, ⟨areaIndex (4,8,9),true,(129013/1000000)⟩, ⟨areaIndex (3,4,8),true,(116627/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(156673/1000000)⟩, ⟨areaIndex (3,4,7),true,(62213/500000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(47927/500000)⟩, ⟨areaIndex (5,8,9),false,(35457/62500)⟩, ⟨areaIndex (4,5,7),false,(35457/62500)⟩,
   ⟨areaIndex (3,4,8),false,(79607/200000)⟩, ⟨areaIndex (1,8,9),false,(141661/200000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[6, 41, 59, 55, 15],⟨areaIndex (0,2,9),true,(102073/1000000)⟩⟩, .regular ⟨.polynomial 13,[7, 31, 1, 49, 21],⟨areaIndex (1,5,9),true,(37731/200000)⟩⟩,
   .regular ⟨.polynomial 14,[61, 28, 2, 30, 14],⟨areaIndex (0,7,9),true,(103381/1000000)⟩⟩, .regular ⟨.polynomial 15,[62, 27, 0, 4, 14],⟨areaIndex (4,7,9),true,(28049/250000)⟩⟩,
   .regular ⟨.polynomial 16,[59, 41, 52, 48, 18],⟨areaIndex (1,3,9),true,(97757/1000000)⟩⟩, .regular ⟨.polynomial 17,[60, 35, 3, 46, 20],⟨areaIndex (2,5,9),true,(5241/40000)⟩⟩,
   .regular ⟨.polynomial 18,[54, 32, 4, 2, 18],⟨areaIndex (1,7,9),true,(4551/40000)⟩⟩, .regular ⟨.polynomial 19,[37, 31, 8, 33, 14],⟨areaIndex (4,7,9),true,(134917/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[64, 43, 50, 61, 57, 53, 21],⟨areaIndex (1,2,8),true,(176901/1000000)⟩⟩, .regular ⟨.polynomial 21,[59, 44, 38, 62, 58, 45, 22],⟨areaIndex (1,7,8),true,(125473/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[72, 44, 40, 73, 10, 14, 30],⟨areaIndex (3,5,7),true,(103431/1000000)⟩⟩, .regular ⟨.polynomial 23,[73, 44, 11, 13, 70, 46, 23],⟨areaIndex (0,3,8),true,(373/3125)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(373/3125)⟩, ⟨areaIndex (3,5,7),true,(103431/1000000)⟩, ⟨areaIndex (1,7,8),true,(125473/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(176901/1000000)⟩, ⟨areaIndex (4,7,9),true,(134917/1000000)⟩, ⟨areaIndex (1,7,9),true,(4551/40000)⟩,
   ⟨areaIndex (2,5,9),true,(5241/40000)⟩, ⟨areaIndex (1,3,9),true,(97757/1000000)⟩, ⟨areaIndex (4,7,9),true,(28049/250000)⟩,
   ⟨areaIndex (0,7,9),true,(103381/1000000)⟩, ⟨areaIndex (1,5,9),true,(37731/200000)⟩, ⟨areaIndex (0,2,9),true,(102073/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[80, 41, 64, 72, 75, 61, 21],⟨areaIndex (0,1,7),true,(54323/500000)⟩⟩, .regular ⟨.polynomial 25,[78, 38, 55, 13, 73, 7, 25],⟨areaIndex (0,2,8),true,(137617/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[68, 38, 51, 4, 9, 43, 29],⟨areaIndex (3,7,8),true,(11923/125000)⟩⟩, .regular ⟨.polynomial 27,[69, 39, 65, 48, 67, 16, 25],⟨areaIndex (3,4,7),true,(144693/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 79, 68],⟨areaIndex (0,1,3),true,(147323/500000)⟩⟩, .regular ⟨.polynomial 29,[3, 77, 59],⟨areaIndex (0,2,4),true,(323617/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 78, 20],⟨areaIndex (0,3,4),true,(328987/1000000)⟩⟩, .regular ⟨.polynomial 31,[40, 39, 49],⟨areaIndex (0,5,9),false,(43081/62500)⟩⟩,
   .regular ⟨.polynomial 32,[77, 17, 44],⟨areaIndex (0,8,9),true,(289381/1000000)⟩⟩, .regular ⟨.polynomial 33,[12, 70, 63],⟨areaIndex (1,2,4),true,(362901/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[38, 37, 52],⟨areaIndex (1,5,9),false,(771987/1000000)⟩⟩, .regular ⟨.polynomial 35,[72, 13, 52],⟨areaIndex (1,4,7),true,(311473/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(311473/1000000)⟩, ⟨areaIndex (1,5,9),false,(771987/1000000)⟩, ⟨areaIndex (1,2,4),true,(362901/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(289381/1000000)⟩, ⟨areaIndex (0,5,9),false,(43081/62500)⟩, ⟨areaIndex (0,3,4),true,(328987/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(323617/1000000)⟩, ⟨areaIndex (0,1,3),true,(147323/500000)⟩, ⟨areaIndex (3,4,7),true,(144693/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(11923/125000)⟩, ⟨areaIndex (0,2,8),true,(137617/1000000)⟩, ⟨areaIndex (0,1,7),true,(54323/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[14, 17, 48],⟨areaIndex (1,8,9),true,(41531/125000)⟩⟩, .regular ⟨.polynomial 37,[68, 64, 17],⟨areaIndex (2,4,9),true,(320917/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[28, 61, 57],⟨areaIndex (3,4,5),true,(302627/1000000)⟩⟩, .regular ⟨.polynomial 39,[16, 61, 53],⟨areaIndex (3,5,9),true,(289431/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[9],⟨areaIndex (0,1,3),false,(671013/1000000)⟩⟩, .regular ⟨.polynomial 40,[12],⟨areaIndex (0,3,4),false,(352677/500000)⟩⟩,
   .regular ⟨.polynomial 41,[84],⟨areaIndex (0,1,4),false,(153/500)⟩⟩, .regular ⟨.polynomial 42,[5],⟨areaIndex (2,4,5),false,(679083/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[62],⟨areaIndex (2,5,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 44,[63],⟨areaIndex (3,4,9),false,(186137/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[7],⟨areaIndex (3,5,9),false,(57751/100000)⟩⟩, .support 46 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [13, 3] ⟨areaIndex (1,2,5),true,(122001/1000000)⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(122001/1000000)⟩, ⟨areaIndex (3,5,9),false,(57751/100000)⟩, ⟨areaIndex (3,4,9),false,(186137/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(679083/1000000)⟩, ⟨areaIndex (0,1,4),false,(153/500)⟩,
   ⟨areaIndex (0,3,4),false,(352677/500000)⟩, ⟨areaIndex (0,1,3),false,(671013/1000000)⟩, ⟨areaIndex (3,5,9),true,(289431/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(302627/1000000)⟩, ⟨areaIndex (2,4,9),true,(320917/1000000)⟩, ⟨areaIndex (1,8,9),true,(41531/125000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.support 47 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [36, 3] ⟨areaIndex (0,2,5),true,(50253/500000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[8, 89, 100, 24, 6, 7],⟨areaIndex (0,4,7),false,(276123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[9, 90, 101, 25, 105, 56],⟨areaIndex (1,4,7),false,(315881/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[10, 91, 102, 26, 105, 56],⟨areaIndex (1,5,7),false,(702813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[62, 74, 37, 103, 98, 75, 65],⟨areaIndex (5,7,8),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,5, false⟩,[3, 70, 98, 101, 107, 57, 1],⟨areaIndex (1,5,8),false,(546713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[4, 71, 99, 102, 101, 34],⟨areaIndex (4,8,9),true,(17449/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[63, 0, 22, 103, 63],⟨areaIndex (0,8,9),false,(129509/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[64, 1, 23, 104, 113, 22, 99],⟨areaIndex (1,2,8),true,(9087/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,5, false⟩,[1, 69, 42, 102, 111, 3, 22],⟨areaIndex (1,5,7),false,(611793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,1,3, true⟩,[65, 88, 95, 1, 51, 64],⟨areaIndex (1,3,8),false,(166947/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,4,5, true⟩,[65, 31, 23, 99, 63, 60],⟨areaIndex (4,5,7),false,(260651/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(260651/500000)⟩, ⟨areaIndex (1,3,8),false,(166947/250000)⟩, ⟨areaIndex (1,5,7),false,(611793/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(9087/50000)⟩, ⟨areaIndex (0,8,9),false,(129509/200000)⟩, ⟨areaIndex (4,8,9),true,(17449/125000)⟩,
   ⟨areaIndex (1,5,8),false,(546713/1000000)⟩, ⟨areaIndex (5,7,8),true,(4599/40000)⟩, ⟨areaIndex (1,5,7),false,(702813/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(315881/500000)⟩, ⟨areaIndex (0,4,7),false,(276123/500000)⟩, ⟨areaIndex (0,2,5),true,(50253/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[1, 33, 38, 100, 103, 92, 86],⟨areaIndex (2,7,9),true,(118903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[10, 78, 39, 98, 103, 33],⟨areaIndex (3,4,8),true,(123461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[65, 42, 43, 26, 116, 112, 50],⟨areaIndex (0,5,7),true,(110553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[66, 8, 26, 100, 117, 113, 51],⟨areaIndex (0,5,8),true,(98241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[67, 9, 27, 101, 67],⟨areaIndex (1,8,9),false,(661713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[68, 10, 28, 102, 56, 83],⟨areaIndex (4,5,8),true,(773/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[1, 78, 47, 44, 108, 4, 91],⟨areaIndex (3,4,7),true,(11419/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[68, 1, 90, 5, 118, 116, 4],⟨areaIndex (0,7,8),true,(15791/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[21, 82, 90, 45, 39, 122, 62],⟨areaIndex (0,1,7),true,(125983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[9, 16, 86, 3, 73, 11],⟨areaIndex (1,5,8),false,(493803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[10, 17, 87, 4, 88, 50],⟨areaIndex (4,8,9),true,(9301/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,3,4, true⟩,[71, 85, 51, 91, 72, 25],⟨areaIndex (3,4,7),false,(182283/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(182283/500000)⟩, ⟨areaIndex (4,8,9),true,(9301/62500)⟩, ⟨areaIndex (1,5,8),false,(493803/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(125983/1000000)⟩, ⟨areaIndex (0,7,8),true,(15791/125000)⟩, ⟨areaIndex (3,4,7),true,(11419/62500)⟩,
   ⟨areaIndex (4,5,8),true,(773/8000)⟩, ⟨areaIndex (1,8,9),false,(661713/1000000)⟩, ⟨areaIndex (0,5,8),true,(98241/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(110553/1000000)⟩, ⟨areaIndex (3,4,8),true,(123461/1000000)⟩, ⟨areaIndex (2,7,9),true,(118903/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[72, 85, 1, 6, 42, 23, 59],⟨areaIndex (0,2,8),true,(183339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[73, 86, 2, 7, 39, 25, 116],⟨areaIndex (1,2,8),true,(19869/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[74, 87, 3, 8, 74],⟨areaIndex (5,8,9),false,(507871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,3,5, true⟩,[0, 87, 89, 22, 98, 28],⟨areaIndex (3,5,7),false,(21811/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,4,9, true⟩,[1, 88, 90, 23, 94, 5],⟨areaIndex (4,7,9),true,(77167/500000)⟩⟩, .regular ⟨.polynomial 48,[50, 94],⟨areaIndex (1,3,4),true,(347617/500000)⟩⟩,
   .regular ⟨.polynomial 49,[9, 129, 118],⟨areaIndex (0,1,3),true,(311983/1000000)⟩⟩, .regular ⟨.polynomial 50,[6, 127, 109],⟨areaIndex (0,2,4),true,(369339/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[128, 12, 97],⟨areaIndex (0,4,7),true,(39041/125000)⟩⟩, .regular ⟨.polynomial 52,[7, 118, 111],⟨areaIndex (1,2,4),true,(38469/100000)⟩⟩,
   .regular ⟨.polynomial 1,[85, 119, 11],⟨areaIndex (1,8,9),false,(652489/1000000)⟩⟩, .regular ⟨.polynomial 53,[114, 22, 6],⟨areaIndex (2,4,9),true,(366237/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(366237/1000000)⟩, ⟨areaIndex (1,8,9),false,(652489/1000000)⟩, ⟨areaIndex (1,2,4),true,(38469/100000)⟩,
   ⟨areaIndex (0,4,7),true,(39041/125000)⟩, ⟨areaIndex (0,2,4),true,(369339/1000000)⟩, ⟨areaIndex (0,1,3),true,(311983/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(347617/500000)⟩, ⟨areaIndex (4,7,9),true,(77167/500000)⟩, ⟨areaIndex (3,5,7),false,(21811/62500)⟩,
   ⟨areaIndex (5,8,9),false,(507871/1000000)⟩, ⟨areaIndex (1,2,8),true,(19869/100000)⟩, ⟨areaIndex (0,2,8),true,(183339/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 54,[112, 23, 96],⟨areaIndex (2,8,9),true,(304903/1000000)⟩⟩, .regular ⟨.polynomial 55,[19, 102, 32],⟨areaIndex (4,5,7),true,(1523/5000)⟩⟩,
   .regular ⟨.polynomial 3,[86, 9, 100],⟨areaIndex (4,5,7),false,(252989/500000)⟩⟩, .regular ⟨.polynomial 56,[34, 101, 99],⟨areaIndex (5,8,9),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 57,[145, 138, 142, 8, 45],⟨areaIndex (0,2,5),true,(70257/500000)⟩⟩, .regular ⟨.polynomial 58,[143, 136, 83, 139, 57],⟨areaIndex (0,1,4),true,(106567/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[144, 137, 84, 140, 47],⟨areaIndex (0,5,9),true,(240053/1000000)⟩⟩, .regular ⟨.polynomial 59,[148, 82, 145, 9, 48],⟨areaIndex (1,2,5),true,(164531/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[149, 128, 2, 135, 99],⟨areaIndex (0,1,9),true,(47979/500000)⟩⟩, .regular ⟨.polynomial 60,[14, 84, 147, 15, 98],⟨areaIndex (0,1,4),true,(114663/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[141, 16, 51, 48, 97],⟨areaIndex (0,3,4),true,(475827/1000000)⟩⟩, .regular ⟨.polynomial 8,[1, 113, 145, 131, 103],⟨areaIndex (1,4,5),true,(32749/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(32749/200000)⟩, ⟨areaIndex (0,3,4),true,(475827/1000000)⟩, ⟨areaIndex (0,1,4),true,(114663/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(47979/500000)⟩, ⟨areaIndex (1,2,5),true,(164531/1000000)⟩, ⟨areaIndex (0,5,9),true,(240053/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(106567/1000000)⟩, ⟨areaIndex (0,2,5),true,(70257/500000)⟩, ⟨areaIndex (5,8,9),true,(12039/40000)⟩,
   ⟨areaIndex (4,5,7),false,(252989/500000)⟩, ⟨areaIndex (4,5,7),true,(1523/5000)⟩, ⟨areaIndex (2,8,9),true,(304903/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 62,[18, 114, 100, 50, 99],⟨areaIndex (3,4,5),true,(420529/1000000)⟩⟩, .regular ⟨.polynomial 63,[1, 26, 134, 115, 100],⟨areaIndex (4,5,8),true,(99417/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 21, 116, 115, 11],⟨areaIndex (4,8,9),true,(157883/1000000)⟩⟩, .regular ⟨.polynomial 64,[150, 63, 18, 139, 27],⟨areaIndex (0,1,7),true,(15913/100000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 16, 147, 143, 103],⟨areaIndex (0,2,9),true,(55733/500000)⟩⟩, .regular ⟨.polynomial 13,[8, 119, 10, 137, 109],⟨areaIndex (1,5,9),true,(264949/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[149, 116, 11, 25, 102],⟨areaIndex (0,7,9),true,(67429/500000)⟩⟩, .regular ⟨.polynomial 65,[146, 63, 1, 135, 58],⟨areaIndex (1,3,9),true,(21061/125000)⟩⟩,
   .regular ⟨.polynomial 66,[21, 59, 147, 16, 19],⟨areaIndex (1,5,9),false,(112607/200000)⟩⟩, .regular ⟨.polynomial 18,[141, 119, 3, 28, 105],⟨areaIndex (1,7,9),true,(69979/500000)⟩⟩,
   .regular ⟨.polynomial 19,[124, 118, 7, 120, 31],⟨areaIndex (4,7,9),true,(77997/500000)⟩⟩, .regular ⟨.polynomial 67,[25, 4, 23, 7, 150, 26, 110],⟨areaIndex (0,2,7),true,(19457/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(19457/125000)⟩, ⟨areaIndex (4,7,9),true,(77997/500000)⟩, ⟨areaIndex (1,7,9),true,(69979/500000)⟩,
   ⟨areaIndex (1,5,9),false,(112607/200000)⟩, ⟨areaIndex (1,3,9),true,(21061/125000)⟩, ⟨areaIndex (0,7,9),true,(67429/500000)⟩,
   ⟨areaIndex (1,5,9),true,(264949/1000000)⟩, ⟨areaIndex (0,2,9),true,(55733/500000)⟩, ⟨areaIndex (0,1,7),true,(15913/100000)⟩,
   ⟨areaIndex (4,8,9),true,(157883/1000000)⟩, ⟨areaIndex (4,5,8),true,(99417/1000000)⟩, ⟨areaIndex (3,4,5),true,(420529/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 68,[158, 2, 126, 8, 17, 72, 116],⟨areaIndex (1,5,7),true,(225217/1000000)⟩⟩, .regular ⟨.polynomial 69,[110, 26, 63, 39, 69, 146, 127],⟨areaIndex (1,3,8),false,(642759/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[14, 161, 160, 150, 164, 43, 34],⟨areaIndex (0,1,4),true,(11711/100000)⟩⟩, .regular ⟨.polynomial 70,[15, 162, 161, 151, 165, 44, 68],⟨areaIndex (3,5,7),true,(66779/500000)⟩⟩,
   .regular ⟨.polynomial 71,[30, 134, 28, 152, 155, 45, 115],⟨areaIndex (2,3,7),true,(97089/1000000)⟩⟩, .regular ⟨.polynomial 72,[31, 127, 29, 4, 156, 27, 116],⟨areaIndex (2,5,7),true,(163911/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[35, 132, 36, 23, 71, 67, 72],⟨areaIndex (1,5,9),true,(293031/1000000)⟩⟩, .regular ⟨.polynomial 74,[26, 127, 24, 143, 14, 62, 70],⟨areaIndex (0,7,8),true,(19693/125000)⟩⟩,
   .regular ⟨.polynomial 75,[24, 128, 1, 144, 159, 63, 71],⟨areaIndex (1,7,8),true,(87003/500000)⟩⟩, .regular ⟨.polynomial 26,[39, 129, 142, 0, 13, 134, 120],⟨areaIndex (3,7,8),true,(53957/500000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 169, 158],⟨areaIndex (0,1,3),true,(34513/100000)⟩⟩, .regular ⟨.polynomial 76,[11, 170, 6],⟨areaIndex (0,2,3),true,(69149/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(69149/200000)⟩, ⟨areaIndex (0,1,3),true,(34513/100000)⟩, ⟨areaIndex (3,7,8),true,(53957/500000)⟩,
   ⟨areaIndex (1,7,8),true,(87003/500000)⟩, ⟨areaIndex (0,7,8),true,(19693/125000)⟩, ⟨areaIndex (1,5,9),true,(293031/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(163911/1000000)⟩, ⟨areaIndex (2,3,7),true,(97089/1000000)⟩, ⟨areaIndex (3,5,7),true,(66779/500000)⟩,
   ⟨areaIndex (0,1,4),true,(11711/100000)⟩, ⟨areaIndex (1,3,8),false,(642759/1000000)⟩, ⟨areaIndex (1,5,7),true,(225217/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 77,[25, 128, 74],⟨areaIndex (0,3,9),false,(590447/1000000)⟩⟩, .regular ⟨.polynomial 78,[169, 129, 22],⟨areaIndex (0,8,9),false,(314627/500000)⟩⟩,
   .regular ⟨.polynomial 79,[44, 125, 76],⟨areaIndex (1,3,9),false,(48151/125000)⟩⟩, .regular ⟨.polynomial 35,[160, 6, 140],⟨areaIndex (1,4,7),true,(180003/500000)⟩⟩,
   .regular ⟨.polynomial 80,[11, 152, 6],⟨areaIndex (2,3,8),true,(298003/1000000)⟩⟩, .regular ⟨.polynomial 39,[13, 147, 139],⟨areaIndex (3,5,9),true,(159779/500000)⟩⟩,
   .regular ⟨.polynomial 40,[31],⟨areaIndex (0,1,3),false,(524173/1000000)⟩⟩, .regular ⟨.polynomial 40,[8],⟨areaIndex (0,3,4),false,(65487/100000)⟩⟩,
   .regular ⟨.polynomial 41,[50],⟨areaIndex (0,1,4),false,(152383/500000)⟩⟩, .regular ⟨.polynomial 41,[18],⟨areaIndex (1,3,4),false,(88289/100000)⟩⟩,
   .regular ⟨.polynomial 45,[33],⟨areaIndex (3,5,9),false,(57451/125000)⟩⟩, .regular ⟨.polynomial 45,[5],⟨areaIndex (3,4,5),false,(560579/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(560579/1000000)⟩, ⟨areaIndex (3,5,9),false,(57451/125000)⟩, ⟨areaIndex (1,3,4),false,(88289/100000)⟩,
   ⟨areaIndex (0,1,4),false,(152383/500000)⟩, ⟨areaIndex (0,3,4),false,(65487/100000)⟩, ⟨areaIndex (0,1,3),false,(524173/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(159779/500000)⟩, ⟨areaIndex (2,3,8),true,(298003/1000000)⟩, ⟨areaIndex (1,4,7),true,(180003/500000)⟩,
   ⟨areaIndex (1,3,9),false,(48151/125000)⟩, ⟨areaIndex (0,8,9),false,(314627/500000)⟩, ⟨areaIndex (0,3,9),false,(590447/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.support 81 ⟨areaIndex (0,1,3), areaIndex (0,3,9), areaIndex (0,1,9), (1023/1000)⟩ [13, 11] ⟨areaIndex (0,1,9),true,(14593/100000)⟩, .support 47 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [42, 88] ⟨areaIndex (0,2,5),true,(21031/125000)⟩,
   .support 82 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [49, 12] ⟨areaIndex (0,2,9),true,(23471/200000)⟩, .regular ⟨.polynomial 83,[38],⟨areaIndex (2,3,5),false,(579471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[9, 176, 187, 36, 7, 8],⟨areaIndex (0,4,7),false,(238283/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[10, 177, 188, 37, 42, 59],⟨areaIndex (3,4,7),true,(51943/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[11, 178, 189, 38, 47, 23, 7],⟨areaIndex (5,7,9),false,(100969/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[18, 161, 36, 190, 75, 162, 51],⟨areaIndex (5,7,8),true,(126583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[3, 157, 24, 188, 187, 33],⟨areaIndex (4,8,9),true,(165873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,5,9, true⟩,[4, 158, 25, 189, 50, 141, 2],⟨areaIndex (5,8,9),false,(225931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,9, false⟩,[12, 4, 18, 182, 38, 178],⟨areaIndex (1,7,9),true,(28361/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[33, 25, 26, 183, 186, 175, 58],⟨areaIndex (2,7,9),true,(123659/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(123659/1000000)⟩, ⟨areaIndex (1,7,9),true,(28361/200000)⟩, ⟨areaIndex (5,8,9),false,(225931/500000)⟩,
   ⟨areaIndex (4,8,9),true,(165873/1000000)⟩, ⟨areaIndex (5,7,8),true,(126583/1000000)⟩, ⟨areaIndex (5,7,9),false,(100969/500000)⟩,
   ⟨areaIndex (3,4,7),true,(51943/250000)⟩, ⟨areaIndex (0,4,7),false,(238283/500000)⟩, ⟨areaIndex (2,3,5),false,(579471/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(23471/200000)⟩, ⟨areaIndex (0,2,5),true,(21031/125000)⟩, ⟨areaIndex (0,1,9),true,(14593/100000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,3,9, false⟩,[147, 37, 1, 20, 21, 98],⟨areaIndex (3,7,9),false,(12411/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,4,5, false⟩,[148, 38, 2, 21, 49, 163],⟨areaIndex (4,5,7),true,(153967/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 34, 32, 33, 203, 27, 200],⟨areaIndex (0,1,7),true,(82159/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[16, 161, 169, 35, 27, 13, 12],⟨areaIndex (0,2,7),true,(86933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,3,4, true⟩,[148, 162, 41, 2, 16, 102],⟨areaIndex (3,4,7),false,(338311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,3,5, true⟩,[7, 161, 163, 9, 172, 18],⟨areaIndex (3,5,7),false,(251279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,4,9, true⟩,[8, 162, 164, 10, 168, 9],⟨areaIndex (4,7,9),true,(88487/500000)⟩⟩, .regular ⟨.polynomial 48,[33, 168],⟨areaIndex (1,3,4),true,(176941/250000)⟩⟩,
   .regular ⟨.polynomial 49,[5, 203, 192],⟨areaIndex (0,1,3),true,(175159/500000)⟩⟩, .regular ⟨.polynomial 84,[5, 204, 40],⟨areaIndex (0,2,3),true,(72791/200000)⟩⟩,
   .regular ⟨.polynomial 53,[185, 10, 3],⟨areaIndex (2,4,9),true,(393633/1000000)⟩⟩, .regular ⟨.polynomial 3,[155, 4, 169],⟨areaIndex (4,5,7),false,(241669/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(241669/500000)⟩, ⟨areaIndex (2,4,9),true,(393633/1000000)⟩, ⟨areaIndex (0,2,3),true,(72791/200000)⟩,
   ⟨areaIndex (0,1,3),true,(175159/500000)⟩, ⟨areaIndex (1,3,4),true,(176941/250000)⟩, ⟨areaIndex (4,7,9),true,(88487/500000)⟩,
   ⟨areaIndex (3,5,7),false,(251279/1000000)⟩, ⟨areaIndex (3,4,7),false,(338311/1000000)⟩, ⟨areaIndex (0,2,7),true,(86933/500000)⟩,
   ⟨areaIndex (0,1,7),true,(82159/500000)⟩, ⟨areaIndex (4,5,7),true,(153967/500000)⟩, ⟨areaIndex (3,7,9),false,(12411/62500)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 56,[16, 170, 168],⟨areaIndex (5,8,9),true,(312583/1000000)⟩⟩, .regular ⟨.polynomial 85,[4, 207, 211, 62, 28],⟨areaIndex (0,3,5),true,(252099/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[212, 205, 25, 208, 29],⟨areaIndex (0,5,9),true,(128153/500000)⟩⟩, .regular ⟨.polynomial 86,[213, 195, 26, 63, 54],⟨areaIndex (0,1,4),true,(9817/62500)⟩⟩,
   .regular ⟨.polynomial 7,[65, 200, 211, 8, 33],⟨areaIndex (3,4,7),true,(41999/200000)⟩⟩, .regular ⟨.polynomial 87,[34, 115, 33, 38, 9],⟨areaIndex (0,3,9),false,(247137/500000)⟩⟩,
   .regular ⟨.polynomial 88,[8, 185, 4, 37, 26],⟨areaIndex (0,3,8),true,(188057/1000000)⟩⟩, .regular ⟨.polynomial 89,[3, 66, 213, 11, 35],⟨areaIndex (1,4,5),true,(6293/31250)⟩⟩,
   .regular ⟨.polynomial 90,[4, 23, 211, 201, 167],⟨areaIndex (0,4,8),true,(101303/1000000)⟩⟩, .regular ⟨.polynomial 91,[0, 14, 212, 182, 28],⟨areaIndex (4,8,9),true,(3461/20000)⟩⟩,
   .regular ⟨.polynomial 63,[2, 0, 203, 184, 169],⟨areaIndex (4,5,8),true,(3473/31250)⟩⟩, .regular ⟨.polynomial 10,[0, 16, 185, 184, 11],⟨areaIndex (4,8,9),true,(87113/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(87113/500000)⟩, ⟨areaIndex (4,5,8),true,(3473/31250)⟩, ⟨areaIndex (4,8,9),true,(3461/20000)⟩,
   ⟨areaIndex (0,4,8),true,(101303/1000000)⟩, ⟨areaIndex (1,4,5),true,(6293/31250)⟩, ⟨areaIndex (0,3,8),true,(188057/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(247137/500000)⟩, ⟨areaIndex (3,4,7),true,(41999/200000)⟩, ⟨areaIndex (0,1,4),true,(9817/62500)⟩,
   ⟨areaIndex (0,5,9),true,(128153/500000)⟩, ⟨areaIndex (0,3,5),true,(252099/1000000)⟩, ⟨areaIndex (5,8,9),true,(312583/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 12,[35, 13, 215, 211, 171],⟨areaIndex (0,2,9),true,(136401/1000000)⟩⟩, .regular ⟨.polynomial 17,[172, 124, 212, 187, 14],⟨areaIndex (1,5,9),false,(106249/200000)⟩⟩,
   .regular ⟨.polynomial 92,[182, 12, 13, 221, 184, 7, 8],⟨areaIndex (5,7,8),true,(141631/1000000)⟩⟩, .regular ⟨.polynomial 70,[7, 222, 221, 211, 225, 10, 21],⟨areaIndex (0,1,4),true,(186671/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[208, 223, 219, 212, 43, 27, 23],⟨areaIndex (0,1,9),true,(202667/1000000)⟩⟩, .regular ⟨.polynomial 94,[227, 5, 14, 210, 0, 6, 3],⟨areaIndex (0,4,8),true,(58883/500000)⟩⟩,
   .regular ⟨.polynomial 73,[46, 4, 45, 43, 22, 15, 192],⟨areaIndex (0,1,3),false,(441737/1000000)⟩⟩, .regular ⟨.polynomial 73,[22, 193, 23, 16, 46, 44, 47],⟨areaIndex (1,5,9),true,(108591/250000)⟩⟩,
   .regular ⟨.polynomial 95,[23, 190, 216, 17, 227, 0, 45],⟨areaIndex (0,1,7),true,(2633/12500)⟩⟩, .regular ⟨.polynomial 74,[43, 189, 18, 205, 8, 6, 132],⟨areaIndex (0,7,8),true,(192163/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[1, 229, 218],⟨areaIndex (0,1,3),true,(2479/6250)⟩⟩, .regular ⟨.polynomial 40,[0],⟨areaIndex (0,3,4),false,(3771/6250)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(3771/6250)⟩, ⟨areaIndex (0,1,3),true,(2479/6250)⟩, ⟨areaIndex (0,7,8),true,(192163/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(2633/12500)⟩, ⟨areaIndex (1,5,9),true,(108591/250000)⟩, ⟨areaIndex (0,1,3),false,(441737/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(58883/500000)⟩, ⟨areaIndex (0,1,9),true,(202667/1000000)⟩, ⟨areaIndex (0,1,4),true,(186671/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(141631/1000000)⟩, ⟨areaIndex (1,5,9),false,(106249/200000)⟩, ⟨areaIndex (0,2,9),true,(136401/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 41,[28],⟨areaIndex (0,1,4),false,(73059/250000)⟩⟩, .regular ⟨.polynomial 41,[9],⟨areaIndex (1,3,4),false,(813329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[7, 222, 233, 5, 1, 2],⟨areaIndex (0,4,7),false,(25677/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[8, 223, 234, 6, 11, 1],⟨areaIndex (1,4,7),false,(86313/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[1, 201, 6, 10, 12, 0],⟨areaIndex (1,4,8),false,(17951/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(17951/200000)⟩, ⟨areaIndex (1,4,7),false,(86313/200000)⟩, ⟨areaIndex (0,4,7),false,(25677/62500)⟩,
   ⟨areaIndex (1,3,4),false,(813329/1000000)⟩, ⟨areaIndex (0,1,4),false,(73059/250000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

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
  exact false_of_endpoints (l := 222) (u := 0)
    (index := areaIndex (1,4,8)) (low := (93/1000))
    (high := (17951/200000)) hb16
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpmmmmStage0
