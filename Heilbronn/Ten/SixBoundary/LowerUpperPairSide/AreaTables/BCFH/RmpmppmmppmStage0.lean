module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmppmmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmppmmppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(688187/1000000)), ((21139/200000),(104299/200000)), ((29897/62500),(881577/1000000)), ((83193/200000),(907/1000)), ((29897/62500),(881577/1000000)), ((58149/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((4344/15625),(184993/250000)), ((212863/1000000),(8209/12500)), ((113481/1000000),(46153/62500)), ((45259/100000),(896447/1000000)), ((71/100),(1)), ((119863/1000000),(507011/1000000))]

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,4,8) true, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(47761107867/62500000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(59719579/62500000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(384649375667/500000000000)⟩,
   ⟨areaIndex (0,1,2),false,(266975952967/500000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (47761107867/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (59719579/62500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (384649375667/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (266975952967/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,2,4,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 1 2 4 5 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 9 2 4 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 7 2 3 5 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 8 0 4 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 8 0 2 4 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 8 2 3 4 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,1,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,2,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (1,2,4,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,3,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (1,4,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,5,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (4,5,7,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def terms26 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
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

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .fan (0,1,4) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,2,8) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,3,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (1,2,4) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,2,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,3,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,4,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,4,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (2,5,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (3,5,9) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (4,5,7) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨7,1,3,4,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 1 4 2 5 7 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (0,3,5,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (2,5,7,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def terms52 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms53 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms54 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation55 : Relation := .fan (0,5,9) 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (4,5,8,9)

def clause57 : Clause := [(relation57.index facts false).getD []]

def terms58 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms59 : SignedPoly := [((1),[(0,5,9),(2,5,9)]), ((1023/1000),[(0,5,9)]), ((1023/1000),[(0,2,5)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation60 : Relation := .fan (0,3,5) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 1 4 2 3 5 8

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .fan (4,5,9) 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   clause26_holds S hbox hs,
   clause27_holds S hbox hs,
   clause28_holds S hbox hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   clause52_holds S hs,
   clause53_holds S hs,
   clause54_holds S hs,
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   clause58_holds S hbox hs,
   clause59_holds S hs,
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 45, 26],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 46, 14],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 25, 18],⟨areaIndex (2,3,8),false,(291757/500000)⟩⟩, .regular ⟨.polynomial 3,[61, 50, 58, 56, 11],⟨areaIndex (0,2,5),true,(95139/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[62, 48, 60, 56, 11],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 5,[58, 47, 57, 51, 11],⟨areaIndex (0,2,7),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 6,[64, 33, 2, 47, 13],⟨areaIndex (1,2,5),true,(103321/1000000)⟩⟩, .regular ⟨.polynomial 7,[65, 32, 60, 45, 12],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 36, 46, 37, 8],⟨areaIndex (1,2,3),true,(97033/1000000)⟩⟩, .regular ⟨.polynomial 9,[39, 31, 37, 36, 11],⟨areaIndex (2,4,9),true,(817/8000)⟩⟩,
   .regular ⟨.polynomial 10,[63, 43, 55, 51, 18],⟨areaIndex (2,4,8),true,(941/8000)⟩⟩, .regular ⟨.polynomial 11,[4, 27, 47, 34, 13],⟨areaIndex (1,5,8),true,(212697/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(212697/1000000)⟩, ⟨areaIndex (2,4,8),true,(941/8000)⟩, ⟨areaIndex (2,4,9),true,(817/8000)⟩,
   ⟨areaIndex (1,2,3),true,(97033/1000000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (1,2,5),true,(103321/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(25703/250000)⟩, ⟨areaIndex (0,1,9),true,(25661/250000)⟩, ⟨areaIndex (0,2,5),true,(95139/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(291757/500000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[39, 28, 35, 31, 14],⟨areaIndex (4,5,8),true,(94701/1000000)⟩⟩, .regular ⟨.polynomial 13,[0, 71, 36, 69, 2, 68, 14],⟨areaIndex (0,1,8),true,(13837/125000)⟩⟩,
   .regular ⟨.polynomial 14,[28, 6, 35, 58, 3, 56, 12],⟨areaIndex (2,4,7),true,(121379/1000000)⟩⟩, .regular ⟨.polynomial 15,[44, 47, 31, 55, 38, 50, 12],⟨areaIndex (1,5,7),true,(84949/500000)⟩⟩,
   .regular ⟨.polynomial 16,[62, 36, 58, 5, 60, 37, 15],⟨areaIndex (4,7,9),true,(72909/500000)⟩⟩, .regular ⟨.polynomial 17,[7, 60, 61, 38, 9, 31, 24],⟨areaIndex (7,8,9),true,(5871/62500)⟩⟩,
   .regular ⟨.polynomial 18,[48, 30, 37, 39, 47, 32, 19],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩, .regular ⟨.polynomial 19,[5, 64, 52],⟨areaIndex (0,1,4),true,(37087/125000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 63, 41],⟨areaIndex (0,2,8),true,(72203/250000)⟩⟩, .regular ⟨.polynomial 21,[61, 55, 6],⟨areaIndex (1,2,4),true,(307379/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[57, 54, 3],⟨areaIndex (1,3,8),true,(56303/200000)⟩⟩, .regular ⟨.polynomial 23,[57, 54, 6],⟨areaIndex (1,4,9),true,(165909/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(165909/500000)⟩, ⟨areaIndex (1,3,8),true,(56303/200000)⟩, ⟨areaIndex (1,2,4),true,(307379/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(72203/250000)⟩, ⟨areaIndex (0,1,4),true,(37087/125000)⟩, ⟨areaIndex (3,7,8),true,(19103/200000)⟩,
   ⟨areaIndex (7,8,9),true,(5871/62500)⟩, ⟨areaIndex (4,7,9),true,(72909/500000)⟩, ⟨areaIndex (1,5,7),true,(84949/500000)⟩,
   ⟨areaIndex (2,4,7),true,(121379/1000000)⟩, ⟨areaIndex (0,1,8),true,(13837/125000)⟩, ⟨areaIndex (4,5,8),true,(94701/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[40, 5, 36],⟨areaIndex (3,5,7),true,(56303/200000)⟩⟩, .regular ⟨.polynomial 25,[12, 39, 37],⟨areaIndex (4,5,7),true,(280701/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[77],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩, .regular ⟨.polynomial 26,[84],⟨areaIndex (0,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 27,[65],⟨areaIndex (0,1,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 28,[56],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 29,[49],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 29,[60],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 30,[59],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[6, 68, 83, 87, 4, 5],⟨areaIndex (0,4,7),false,(157/250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[5, 67, 79, 20, 92, 41],⟨areaIndex (0,2,8),false,(642157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[6, 68, 80, 21, 30, 41],⟨areaIndex (0,8,9),false,(159961/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(159961/250000)⟩, ⟨areaIndex (0,2,8),false,(642157/1000000)⟩, ⟨areaIndex (0,4,7),false,(157/250)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (0,1,4),false,(721/1000)⟩, ⟨areaIndex (0,3,4),false,(721/1000)⟩,
   ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (4,5,7),true,(280701/1000000)⟩, ⟨areaIndex (3,5,7),true,(56303/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 69, 81, 22, 89, 14],⟨areaIndex (2,4,8),true,(25833/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 70, 82, 23, 81, 13],⟨areaIndex (4,8,9),true,(132317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[45, 1, 83, 17, 86, 66, 55],⟨areaIndex (3,8,9),true,(120251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[4, 60, 82, 33, 90, 69, 57],⟨areaIndex (3,4,7),true,(123619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[5, 61, 83, 34, 88, 68, 1],⟨areaIndex (3,7,9),true,(1243/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[6, 62, 84, 35, 85, 31, 3],⟨areaIndex (4,7,9),true,(48169/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[8, 56, 85, 87, 90, 59, 1],⟨areaIndex (3,8,9),true,(125179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,2, false⟩,[49, 1, 85, 89, 96, 35],⟨areaIndex (0,2,7),true,(51617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[50, 2, 86, 90, 50],⟨areaIndex (0,4,7),false,(594461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 27, 87, 88, 103, 84, 83],⟨areaIndex (1,2,7),true,(60017/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[50, 21, 30, 81, 84, 74, 68],⟨areaIndex (2,7,9),true,(110469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[51, 63, 35, 24, 38, 76],⟨areaIndex (2,3,8),true,(25803/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(25803/125000)⟩, ⟨areaIndex (2,7,9),true,(110469/1000000)⟩, ⟨areaIndex (1,2,7),true,(60017/500000)⟩,
   ⟨areaIndex (0,4,7),false,(594461/1000000)⟩, ⟨areaIndex (0,2,7),true,(51617/500000)⟩, ⟨areaIndex (3,8,9),true,(125179/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(48169/250000)⟩, ⟨areaIndex (3,7,9),true,(1243/10000)⟩, ⟨areaIndex (3,4,7),true,(123619/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(120251/1000000)⟩, ⟨areaIndex (4,8,9),true,(132317/1000000)⟩, ⟨areaIndex (2,4,8),true,(25833/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[52, 64, 36, 25, 41, 17],⟨areaIndex (2,5,8),false,(554239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[18, 65, 72, 1, 40, 53],⟨areaIndex (1,3,8),false,(57411/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[19, 66, 73, 2, 43, 86],⟨areaIndex (1,5,8),true,(224073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[20, 67, 74, 3, 20],⟨areaIndex (2,3,8),false,(107/200)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[21, 68, 75, 4, 79, 71],⟨areaIndex (4,5,8),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[54, 27, 77, 38, 20, 21],⟨areaIndex (3,4,7),false,(6843/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[55, 1, 77, 17, 112, 34, 109],⟨areaIndex (0,1,8),true,(31493/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[56, 2, 78, 18, 22, 23],⟨areaIndex (3,4,8),false,(104579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 68, 77, 80, 83, 19],⟨areaIndex (2,4,7),true,(221/1600)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 69, 78, 81, 85, 72, 14],⟨areaIndex (3,7,9),true,(129609/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[79, 39],⟨areaIndex (2,3,5),true,(139073/200000)⟩⟩, .regular ⟨.polynomial 32,[4, 104, 92],⟨areaIndex (0,1,4),true,(68693/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(68693/200000)⟩, ⟨areaIndex (2,3,5),true,(139073/200000)⟩, ⟨areaIndex (3,7,9),true,(129609/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(221/1600)⟩, ⟨areaIndex (3,4,8),false,(104579/500000)⟩, ⟨areaIndex (0,1,8),true,(31493/200000)⟩,
   ⟨areaIndex (3,4,7),false,(6843/25000)⟩, ⟨areaIndex (4,5,8),true,(99767/1000000)⟩, ⟨areaIndex (2,3,8),false,(107/200)⟩,
   ⟨areaIndex (1,5,8),true,(224073/1000000)⟩, ⟨areaIndex (1,3,8),false,(57411/100000)⟩, ⟨areaIndex (2,5,8),false,(554239/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[16, 103, 81],⟨areaIndex (0,2,8),true,(144617/500000)⟩⟩, .regular ⟨.polynomial 34,[111, 103, 3],⟨areaIndex (0,3,9),true,(315609/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[16, 96, 5],⟨areaIndex (1,2,4),true,(351159/1000000)⟩⟩, .regular ⟨.polynomial 36,[17, 95, 84],⟨areaIndex (1,2,8),true,(153017/500000)⟩⟩,
   .regular ⟨.polynomial 37,[99, 98, 24],⟨areaIndex (1,3,4),true,(309619/1000000)⟩⟩, .regular ⟨.polynomial 38,[98, 14, 12],⟨areaIndex (1,4,5),true,(10421/25000)⟩⟩,
   .regular ⟨.polynomial 39,[100, 97, 24],⟨areaIndex (1,4,9),true,(94669/250000)⟩⟩, .regular ⟨.polynomial 40,[91, 20, 78],⟨areaIndex (2,5,9),true,(296469/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[84, 25, 78],⟨areaIndex (3,5,9),true,(311179/1000000)⟩⟩, .regular ⟨.polynomial 42,[16, 83, 81],⟨areaIndex (4,5,7),true,(285767/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[128, 117, 125, 123, 41],⟨areaIndex (0,2,5),true,(101513/1000000)⟩⟩, .regular ⟨.polynomial 4,[129, 115, 11, 63, 78],⟨areaIndex (0,1,9),true,(27491/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(27491/250000)⟩, ⟨areaIndex (0,2,5),true,(101513/1000000)⟩, ⟨areaIndex (4,5,7),true,(285767/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(311179/1000000)⟩, ⟨areaIndex (2,5,9),true,(296469/1000000)⟩, ⟨areaIndex (1,4,9),true,(94669/250000)⟩,
   ⟨areaIndex (1,4,5),true,(10421/25000)⟩, ⟨areaIndex (1,3,4),true,(309619/1000000)⟩, ⟨areaIndex (1,2,8),true,(153017/500000)⟩,
   ⟨areaIndex (1,2,4),true,(351159/1000000)⟩, ⟨areaIndex (0,3,9),true,(315609/1000000)⟩, ⟨areaIndex (0,2,8),true,(144617/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 6,[130, 99, 1, 9, 79],⟨areaIndex (1,2,5),true,(113647/1000000)⟩⟩, .regular ⟨.polynomial 7,[131, 63, 126, 111, 78],⟨areaIndex (0,2,9),true,(47713/500000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 102, 112, 104, 44],⟨areaIndex (1,2,3),true,(35679/250000)⟩⟩, .regular ⟨.polynomial 9,[105, 7, 103, 102, 44],⟨areaIndex (2,4,9),true,(27467/250000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 92, 112, 99, 45],⟨areaIndex (1,5,8),true,(56283/250000)⟩⟩, .regular ⟨.polynomial 44,[112, 7, 111, 52, 23],⟨areaIndex (1,5,7),true,(192741/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[113, 36, 112, 20, 24],⟨areaIndex (1,7,9),true,(219/2000)⟩⟩, .regular ⟨.polynomial 46,[128, 112, 124, 56, 23],⟨areaIndex (0,1,8),true,(41631/250000)⟩⟩,
   .regular ⟨.polynomial 47,[19, 96, 129, 103, 28],⟨areaIndex (0,5,8),true,(98777/1000000)⟩⟩, .regular ⟨.polynomial 48,[119, 98, 14, 109, 51],⟨areaIndex (1,3,9),true,(17919/125000)⟩⟩,
   .regular ⟨.polynomial 49,[106, 115, 103, 16, 105, 116, 87],⟨areaIndex (5,7,8),true,(94553/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 126, 127, 104, 9, 97, 90],⟨areaIndex (7,8,9),true,(94869/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(94869/1000000)⟩, ⟨areaIndex (5,7,8),true,(94553/1000000)⟩, ⟨areaIndex (1,3,9),true,(17919/125000)⟩,
   ⟨areaIndex (0,5,8),true,(98777/1000000)⟩, ⟨areaIndex (0,1,8),true,(41631/250000)⟩, ⟨areaIndex (1,7,9),true,(219/2000)⟩,
   ⟨areaIndex (1,5,7),true,(192741/1000000)⟩, ⟨areaIndex (1,5,8),true,(56283/250000)⟩, ⟨areaIndex (2,4,9),true,(27467/250000)⟩,
   ⟨areaIndex (1,2,3),true,(35679/250000)⟩, ⟨areaIndex (0,2,9),true,(47713/500000)⟩, ⟨areaIndex (1,2,5),true,(113647/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 18,[114, 1, 103, 105, 25, 98, 85],⟨areaIndex (3,7,8),true,(23967/250000)⟩⟩, .regular ⟨.polynomial 19,[5, 130, 118],⟨areaIndex (0,1,4),true,(88131/250000)⟩⟩,
   .regular ⟨.polynomial 50,[135, 5, 102],⟨areaIndex (0,3,5),true,(284777/1000000)⟩⟩, .regular ⟨.polynomial 22,[122, 119, 2],⟨areaIndex (1,3,8),true,(70467/250000)⟩⟩,
   .regular ⟨.polynomial 23,[122, 9, 46],⟨areaIndex (1,4,9),true,(49397/125000)⟩⟩, .regular ⟨.polynomial 51,[113, 110, 6],⟨areaIndex (2,5,8),true,(280553/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[106, 5, 7],⟨areaIndex (3,5,7),true,(283421/1000000)⟩⟩, .regular ⟨.polynomial 25,[38, 105, 8],⟨areaIndex (4,5,7),true,(7183/25000)⟩⟩,
   .regular ⟨.polynomial 27,[27],⟨areaIndex (0,1,4),false,(690381/1000000)⟩⟩, .regular ⟨.polynomial 52,[18],⟨areaIndex (1,2,5),true,(35679/250000)⟩⟩,
   .regular ⟨.polynomial 29,[35],⟨areaIndex (3,4,5),false,(60927/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[2, 128, 140, 15, 153, 102],⟨areaIndex (0,2,8),false,(315769/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(315769/500000)⟩, ⟨areaIndex (3,4,5),false,(60927/200000)⟩, ⟨areaIndex (1,2,5),true,(35679/250000)⟩,
   ⟨areaIndex (0,1,4),false,(690381/1000000)⟩, ⟨areaIndex (4,5,7),true,(7183/25000)⟩, ⟨areaIndex (3,5,7),true,(283421/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(280553/1000000)⟩, ⟨areaIndex (1,4,9),true,(49397/125000)⟩, ⟨areaIndex (1,3,8),true,(70467/250000)⟩,
   ⟨areaIndex (0,3,5),true,(284777/1000000)⟩, ⟨areaIndex (0,1,4),true,(88131/250000)⟩, ⟨areaIndex (3,7,8),true,(23967/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[3, 129, 141, 16, 24, 102],⟨areaIndex (0,8,9),false,(628201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[4, 130, 142, 17, 106, 102],⟨areaIndex (1,2,8),false,(25551/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[5, 131, 143, 18, 151, 35],⟨areaIndex (2,4,8),true,(140791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[6, 132, 144, 19, 37, 17, 116],⟨areaIndex (3,8,9),true,(12977/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[7, 133, 145, 20, 144, 11],⟨areaIndex (4,8,9),true,(917/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[5, 122, 144, 57, 39, 129, 1],⟨areaIndex (3,7,9),true,(131791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[6, 123, 145, 58, 146, 26, 1],⟨areaIndex (4,7,9),true,(201911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[58, 117, 146, 148, 41, 120, 1],⟨areaIndex (3,8,9),true,(66947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,2, false⟩,[110, 1, 146, 150, 157, 30],⟨areaIndex (0,2,7),true,(103581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[111, 2, 147, 151, 111],⟨areaIndex (0,4,7),false,(292613/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 22, 148, 149, 164, 42, 144],⟨areaIndex (1,2,7),true,(124537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[9, 128, 139, 0, 42, 137, 125],⟨areaIndex (3,4,7),true,(128239/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(128239/1000000)⟩, ⟨areaIndex (1,2,7),true,(124537/1000000)⟩, ⟨areaIndex (0,4,7),false,(292613/500000)⟩,
   ⟨areaIndex (0,2,7),true,(103581/1000000)⟩, ⟨areaIndex (3,8,9),true,(66947/500000)⟩, ⟨areaIndex (4,7,9),true,(201911/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(131791/1000000)⟩, ⟨areaIndex (4,8,9),true,(917/6250)⟩, ⟨areaIndex (3,8,9),true,(12977/100000)⟩,
   ⟨areaIndex (2,4,8),true,(140791/1000000)⟩, ⟨areaIndex (1,2,8),false,(25551/40000)⟩, ⟨areaIndex (0,8,9),false,(628201/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[112, 17, 30, 143, 146, 136, 40],⟨areaIndex (2,7,9),true,(11211/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[113, 125, 32, 21, 34, 50],⟨areaIndex (2,3,8),true,(211351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[114, 126, 33, 22, 16, 79],⟨areaIndex (2,5,8),false,(68777/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[61, 26, 143, 146, 166, 24, 30],⟨areaIndex (0,5,7),true,(125001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[81, 128, 22, 2, 37, 116],⟨areaIndex (1,3,8),false,(56773/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[82, 129, 23, 3, 19, 149],⟨areaIndex (1,5,8),true,(229301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[83, 130, 24, 4, 83],⟨areaIndex (2,3,8),false,(533447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[84, 131, 25, 5, 142, 134],⟨areaIndex (4,5,8),true,(49963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[117, 24, 140, 59, 83, 21],⟨areaIndex (3,4,7),false,(136753/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[118, 1, 27, 18, 175, 31, 172],⟨areaIndex (0,1,8),true,(17559/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 35, 139, 142, 145, 19],⟨areaIndex (2,4,7),true,(1411/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 36, 140, 143, 147, 50, 15],⟨areaIndex (3,7,9),true,(136789/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(136789/1000000)⟩, ⟨areaIndex (2,4,7),true,(1411/10000)⟩, ⟨areaIndex (0,1,8),true,(17559/100000)⟩,
   ⟨areaIndex (3,4,7),false,(136753/500000)⟩, ⟨areaIndex (4,5,8),true,(49963/500000)⟩, ⟨areaIndex (2,3,8),false,(533447/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(229301/1000000)⟩, ⟨areaIndex (1,3,8),false,(56773/100000)⟩, ⟨areaIndex (0,5,7),true,(125001/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(68777/125000)⟩, ⟨areaIndex (2,3,8),true,(211351/1000000)⟩, ⟨areaIndex (2,7,9),true,(11211/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 53,[134, 36],⟨areaIndex (0,4,9),true,(694719/1000000)⟩⟩, .regular ⟨.polynomial 54,[153, 38],⟨areaIndex (1,3,5),true,(694403/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[143, 37],⟨areaIndex (2,3,5),true,(347859/500000)⟩⟩, .regular ⟨.polynomial 32,[5, 168, 156],⟨areaIndex (0,1,4),true,(36159/100000)⟩⟩,
   .regular ⟨.polynomial 33,[19, 167, 145],⟨areaIndex (0,2,8),true,(289581/1000000)⟩⟩, .regular ⟨.polynomial 34,[175, 167, 5],⟨areaIndex (0,3,9),true,(322789/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[14, 168, 137],⟨areaIndex (0,5,9),true,(311001/1000000)⟩⟩, .regular ⟨.polynomial 35,[20, 161, 8],⟨areaIndex (1,2,4),true,(358637/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[21, 160, 149],⟨areaIndex (1,2,8),true,(310537/1000000)⟩⟩, .regular ⟨.polynomial 37,[164, 163, 21],⟨areaIndex (1,3,4),true,(314239/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[163, 16, 14],⟨areaIndex (1,4,5),true,(422227/1000000)⟩⟩, .regular ⟨.polynomial 39,[165, 52, 28],⟨areaIndex (1,4,9),true,(404411/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(404411/1000000)⟩, ⟨areaIndex (1,4,5),true,(422227/1000000)⟩, ⟨areaIndex (1,3,4),true,(314239/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(310537/1000000)⟩, ⟨areaIndex (1,2,4),true,(358637/1000000)⟩, ⟨areaIndex (0,5,9),true,(311001/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(322789/1000000)⟩, ⟨areaIndex (0,2,8),true,(289581/1000000)⟩, ⟨areaIndex (0,1,4),true,(36159/100000)⟩,
   ⟨areaIndex (2,3,5),true,(347859/500000)⟩, ⟨areaIndex (1,3,5),true,(694403/1000000)⟩, ⟨areaIndex (0,4,9),true,(694719/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 40,[156, 23, 143],⟨areaIndex (2,5,9),true,(29811/100000)⟩⟩, .regular ⟨.polynomial 41,[149, 29, 143],⟨areaIndex (3,5,9),true,(159947/500000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 148, 51],⟨areaIndex (4,5,7),true,(287479/1000000)⟩⟩, .regular ⟨.polynomial 4,[193, 14, 11, 61, 142],⟨areaIndex (0,1,9),true,(28107/250000)⟩⟩,
   .regular ⟨.polynomial 7,[194, 60, 189, 174, 141],⟨areaIndex (0,2,9),true,(48177/500000)⟩⟩, .regular ⟨.polynomial 43,[9, 165, 175, 167, 107],⟨areaIndex (1,2,3),true,(36247/250000)⟩⟩,
   .regular ⟨.polynomial 9,[168, 5, 166, 165, 107],⟨areaIndex (2,4,9),true,(55041/500000)⟩⟩, .regular ⟨.polynomial 56,[184, 7, 18, 172, 46],⟨areaIndex (4,8,9),true,(148061/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[46, 156, 18, 50, 109],⟨areaIndex (1,5,8),true,(114713/500000)⟩⟩, .regular ⟨.polynomial 44,[176, 6, 175, 50, 24],⟨areaIndex (1,5,7),true,(97061/500000)⟩⟩,
   .regular ⟨.polynomial 45,[177, 39, 176, 22, 25],⟨areaIndex (1,7,9),true,(115167/1000000)⟩⟩, .regular ⟨.polynomial 47,[18, 159, 192, 53, 28],⟨areaIndex (0,5,8),true,(19879/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(19879/200000)⟩, ⟨areaIndex (1,7,9),true,(115167/1000000)⟩, ⟨areaIndex (1,5,7),true,(97061/500000)⟩,
   ⟨areaIndex (1,5,8),true,(114713/500000)⟩, ⟨areaIndex (4,8,9),true,(148061/1000000)⟩, ⟨areaIndex (2,4,9),true,(55041/500000)⟩,
   ⟨areaIndex (1,2,3),true,(36247/250000)⟩, ⟨areaIndex (0,2,9),true,(48177/500000)⟩, ⟨areaIndex (0,1,9),true,(28107/250000)⟩,
   ⟨areaIndex (4,5,7),true,(287479/1000000)⟩, ⟨areaIndex (3,5,9),true,(159947/500000)⟩, ⟨areaIndex (2,5,9),true,(29811/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 49,[168, 177, 165, 13, 54, 178, 149],⟨areaIndex (5,7,8),true,(19077/200000)⟩⟩, .regular ⟨.polynomial 17,[6, 188, 24, 166, 8, 159, 152],⟨areaIndex (7,8,9),true,(19013/200000)⟩⟩,
   .regular ⟨.polynomial 18,[176, 1, 165, 167, 23, 160, 147],⟨areaIndex (3,7,8),true,(96017/1000000)⟩⟩, .regular ⟨.polynomial 50,[196, 3, 163],⟨areaIndex (0,3,5),true,(57079/200000)⟩⟩,
   .regular ⟨.polynomial 22,[183, 180, 1],⟨areaIndex (1,3,8),true,(282017/1000000)⟩⟩, .regular ⟨.polynomial 23,[183, 6, 46],⟨areaIndex (1,4,9),true,(205039/500000)⟩⟩,
   .regular ⟨.polynomial 51,[174, 171, 5],⟨areaIndex (2,5,8),true,(56277/200000)⟩⟩, .regular ⟨.polynomial 24,[167, 4, 6],⟨areaIndex (3,5,7),true,(142201/500000)⟩⟩,
   .regular ⟨.polynomial 25,[36, 166, 7],⟨areaIndex (4,5,7),true,(288311/1000000)⟩⟩, .regular ⟨.polynomial 57,[37, 13, 163],⟨areaIndex (4,5,9),true,(340987/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[24],⟨areaIndex (0,1,4),false,(685761/1000000)⟩⟩, .regular ⟨.polynomial 58,[1],⟨areaIndex (2,5,9),false,(659013/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(659013/1000000)⟩, ⟨areaIndex (0,1,4),false,(685761/1000000)⟩, ⟨areaIndex (4,5,9),true,(340987/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(288311/1000000)⟩, ⟨areaIndex (3,5,7),true,(142201/500000)⟩, ⟨areaIndex (2,5,8),true,(56277/200000)⟩,
   ⟨areaIndex (1,4,9),true,(205039/500000)⟩, ⟨areaIndex (1,3,8),true,(282017/1000000)⟩, ⟨areaIndex (0,3,5),true,(57079/200000)⟩,
   ⟨areaIndex (3,7,8),true,(96017/1000000)⟩, ⟨areaIndex (7,8,9),true,(19013/200000)⟩, ⟨areaIndex (5,7,8),true,(19077/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.support 59 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [29, 0] ⟨areaIndex (0,2,5),true,(22131/200000)⟩, .regular ⟨.polynomial 52,[19],⟨areaIndex (1,2,5),true,(36247/250000)⟩⟩,
   .regular ⟨.polynomial 29,[35],⟨areaIndex (3,4,5),false,(152141/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[4, 192, 204, 41, 217, 166],⟨areaIndex (0,2,8),false,(314927/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 193, 205, 42, 24, 166],⟨areaIndex (0,8,9),false,(62617/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[6, 194, 206, 43, 170, 166],⟨areaIndex (1,2,8),false,(637851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 195, 207, 44, 215, 34],⟨areaIndex (2,4,8),true,(71377/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 196, 208, 45, 42, 13],⟨areaIndex (4,8,9),true,(149827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[4, 185, 207, 59, 43, 25, 0],⟨areaIndex (4,7,9),true,(202941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[59, 179, 208, 210, 39, 182, 45],⟨areaIndex (3,8,9),true,(5459/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,2, false⟩,[172, 1, 208, 212, 219, 29],⟨areaIndex (0,2,7),true,(831/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[173, 2, 209, 213, 173],⟨areaIndex (0,4,7),false,(146049/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(146049/250000)⟩, ⟨areaIndex (0,2,7),true,(831/8000)⟩, ⟨areaIndex (3,8,9),true,(5459/40000)⟩,
   ⟨areaIndex (4,7,9),true,(202941/1000000)⟩, ⟨areaIndex (4,8,9),true,(149827/1000000)⟩, ⟨areaIndex (2,4,8),true,(71377/500000)⟩,
   ⟨areaIndex (1,2,8),false,(637851/1000000)⟩, ⟨areaIndex (0,8,9),false,(62617/100000)⟩, ⟨areaIndex (0,2,8),false,(314927/500000)⟩,
   ⟨areaIndex (3,4,5),false,(152141/500000)⟩, ⟨areaIndex (1,2,5),true,(36247/250000)⟩, ⟨areaIndex (0,2,5),true,(22131/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[7, 22, 210, 211, 226, 39, 206],⟨areaIndex (1,2,7),true,(125309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[7, 190, 201, 0, 39, 199, 187],⟨areaIndex (3,4,7),true,(128963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[174, 18, 28, 205, 208, 198, 37],⟨areaIndex (2,7,9),true,(14033/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[175, 187, 30, 22, 33, 48],⟨areaIndex (2,3,8),true,(211769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[176, 188, 31, 23, 14, 141],⟨areaIndex (2,5,8),false,(274933/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[60, 26, 205, 208, 228, 25, 29],⟨areaIndex (0,5,7),true,(125563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[143, 190, 23, 2, 17, 26],⟨areaIndex (0,5,8),true,(49943/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[144, 191, 24, 3, 37, 179],⟨areaIndex (1,3,8),false,(566589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[145, 192, 25, 4, 18, 54],⟨areaIndex (1,5,8),true,(28787/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[146, 193, 26, 5, 204, 196],⟨areaIndex (4,5,8),true,(100011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[179, 25, 202, 59, 145, 19],⟨areaIndex (3,4,7),false,(54689/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[180, 1, 28, 16, 237, 55, 234],⟨areaIndex (0,1,8),true,(178729/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(178729/1000000)⟩, ⟨areaIndex (3,4,7),false,(54689/200000)⟩, ⟨areaIndex (4,5,8),true,(100011/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(28787/125000)⟩, ⟨areaIndex (1,3,8),false,(566589/1000000)⟩, ⟨areaIndex (0,5,8),true,(49943/500000)⟩,
   ⟨areaIndex (0,5,7),true,(125563/1000000)⟩, ⟨areaIndex (2,5,8),false,(274933/500000)⟩, ⟨areaIndex (2,3,8),true,(211769/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(14033/125000)⟩, ⟨areaIndex (3,4,7),true,(128963/1000000)⟩, ⟨areaIndex (1,2,7),true,(125309/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 35, 201, 204, 207, 17],⟨areaIndex (2,4,7),true,(141521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 36, 202, 205, 209, 47, 15],⟨areaIndex (3,7,9),true,(17341/125000)⟩⟩,
   .regular ⟨.polynomial 53,[196, 36],⟨areaIndex (0,4,9),true,(138983/200000)⟩⟩, .regular ⟨.polynomial 54,[215, 38],⟨areaIndex (1,3,5),true,(139047/200000)⟩⟩,
   .regular ⟨.polynomial 31,[205, 37],⟨areaIndex (2,3,5),true,(695867/1000000)⟩⟩, .regular ⟨.polynomial 32,[5, 230, 218],⟨areaIndex (0,1,4),true,(364729/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[235, 11, 202],⟨areaIndex (0,3,5),true,(142943/500000)⟩⟩, .regular ⟨.polynomial 34,[237, 229, 5],⟨areaIndex (0,3,9),true,(40591/125000)⟩⟩,
   .regular ⟨.polynomial 55,[14, 230, 199],⟨areaIndex (0,5,9),true,(311563/1000000)⟩⟩, .regular ⟨.polynomial 35,[20, 223, 8],⟨areaIndex (1,2,4),true,(35983/100000)⟩⟩,
   .regular ⟨.polynomial 36,[21, 222, 211],⟨areaIndex (1,2,8),true,(311309/1000000)⟩⟩, .regular ⟨.polynomial 37,[226, 225, 21],⟨areaIndex (1,3,4),true,(314963/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(314963/1000000)⟩, ⟨areaIndex (1,2,8),true,(311309/1000000)⟩, ⟨areaIndex (1,2,4),true,(35983/100000)⟩,
   ⟨areaIndex (0,5,9),true,(311563/1000000)⟩, ⟨areaIndex (0,3,9),true,(40591/125000)⟩, ⟨areaIndex (0,3,5),true,(142943/500000)⟩,
   ⟨areaIndex (0,1,4),true,(364729/1000000)⟩, ⟨areaIndex (2,3,5),true,(695867/1000000)⟩, ⟨areaIndex (1,3,5),true,(139047/200000)⟩,
   ⟨areaIndex (0,4,9),true,(138983/200000)⟩, ⟨areaIndex (3,7,9),true,(17341/125000)⟩, ⟨areaIndex (2,4,7),true,(141521/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 38,[225, 15, 14],⟨areaIndex (1,4,5),true,(423307/1000000)⟩⟩, .regular ⟨.polynomial 39,[227, 50, 28],⟨areaIndex (1,4,9),true,(102777/250000)⟩⟩,
   .regular ⟨.polynomial 40,[218, 23, 205],⟨areaIndex (2,5,9),true,(37283/125000)⟩⟩, .regular ⟨.polynomial 41,[211, 29, 205],⟨areaIndex (3,5,9),true,(12899/40000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 210, 51],⟨areaIndex (4,5,7),true,(72099/250000)⟩⟩, .regular ⟨.polynomial 4,[255, 14, 11, 60, 204],⟨areaIndex (0,1,9),true,(28293/250000)⟩⟩,
   .regular ⟨.polynomial 7,[256, 59, 251, 236, 203],⟨areaIndex (0,2,9),true,(4819/50000)⟩⟩, .regular ⟨.polynomial 43,[9, 227, 237, 229, 169],⟨areaIndex (1,2,3),true,(145351/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[230, 5, 228, 227, 169],⟨areaIndex (2,4,9),true,(55051/500000)⟩⟩, .regular ⟨.polynomial 56,[246, 7, 18, 234, 46],⟨areaIndex (4,8,9),true,(74997/500000)⟩⟩,
   .regular ⟨.polynomial 61,[45, 218, 15, 51, 171],⟨areaIndex (0,5,8),true,(50019/500000)⟩⟩, .regular ⟨.polynomial 11,[45, 219, 19, 52, 172],⟨areaIndex (1,5,8),true,(115277/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(115277/500000)⟩, ⟨areaIndex (0,5,8),true,(50019/500000)⟩, ⟨areaIndex (4,8,9),true,(74997/500000)⟩,
   ⟨areaIndex (2,4,9),true,(55051/500000)⟩, ⟨areaIndex (1,2,3),true,(145351/1000000)⟩, ⟨areaIndex (0,2,9),true,(4819/50000)⟩,
   ⟨areaIndex (0,1,9),true,(28293/250000)⟩, ⟨areaIndex (4,5,7),true,(72099/250000)⟩, ⟨areaIndex (3,5,9),true,(12899/40000)⟩,
   ⟨areaIndex (2,5,9),true,(37283/125000)⟩, ⟨areaIndex (1,4,9),true,(102777/250000)⟩, ⟨areaIndex (1,4,5),true,(423307/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 44,[239, 7, 238, 52, 25],⟨areaIndex (1,5,7),true,(194811/1000000)⟩⟩, .regular ⟨.polynomial 45,[240, 40, 239, 23, 26],⟨areaIndex (1,7,9),true,(116203/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[21, 239, 222, 16, 55, 14, 209],⟨areaIndex (2,3,8),true,(211899/1000000)⟩⟩, .regular ⟨.polynomial 49,[231, 240, 228, 14, 56, 241, 212],⟨areaIndex (5,7,8),true,(47807/500000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 251, 25, 229, 9, 222, 215],⟨areaIndex (7,8,9),true,(9509/100000)⟩⟩, .regular ⟨.polynomial 18,[239, 1, 228, 230, 24, 223, 210],⟨areaIndex (3,7,8),true,(96063/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[259, 7, 226],⟨areaIndex (0,3,5),true,(143019/500000)⟩⟩, .regular ⟨.polynomial 22,[246, 243, 1],⟨areaIndex (1,3,8),true,(282063/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[246, 6, 47],⟨areaIndex (1,4,9),true,(25759/62500)⟩⟩, .regular ⟨.polynomial 51,[237, 234, 5],⟨areaIndex (2,5,8),true,(140807/500000)⟩⟩,
   .regular ⟨.polynomial 24,[230, 4, 6],⟨areaIndex (3,5,7),true,(284677/1000000)⟩⟩, .regular ⟨.polynomial 25,[37, 229, 7],⟨areaIndex (4,5,7),true,(2309/8000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(2309/8000)⟩, ⟨areaIndex (3,5,7),true,(284677/1000000)⟩, ⟨areaIndex (2,5,8),true,(140807/500000)⟩,
   ⟨areaIndex (1,4,9),true,(25759/62500)⟩, ⟨areaIndex (1,3,8),true,(282063/1000000)⟩, ⟨areaIndex (0,3,5),true,(143019/500000)⟩,
   ⟨areaIndex (3,7,8),true,(96063/1000000)⟩, ⟨areaIndex (7,8,9),true,(9509/100000)⟩, ⟨areaIndex (5,7,8),true,(47807/500000)⟩,
   ⟨areaIndex (2,3,8),true,(211899/1000000)⟩, ⟨areaIndex (1,7,9),true,(116203/1000000)⟩, ⟨areaIndex (1,5,7),true,(194811/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 57,[38, 14, 226],⟨areaIndex (4,5,9),true,(68601/200000)⟩⟩, .regular ⟨.polynomial 27,[25],⟨areaIndex (0,1,4),false,(685037/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[1],⟨areaIndex (2,5,9),false,(131399/200000)⟩⟩, .support 59 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [30, 0] ⟨areaIndex (0,2,5),true,(111469/1000000)⟩,
   .regular ⟨.polynomial 52,[20],⟨areaIndex (1,2,5),true,(145351/1000000)⟩⟩, .regular ⟨.polynomial 29,[36],⟨areaIndex (3,4,5),false,(304133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[4, 255, 267, 42, 280, 229],⟨areaIndex (0,2,8),false,(157397/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 256, 268, 43, 25, 229],⟨areaIndex (0,8,9),false,(3129/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[6, 257, 269, 44, 233, 229],⟨areaIndex (1,2,8),false,(127541/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 258, 270, 45, 278, 35],⟨areaIndex (2,4,8),true,(143067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 259, 271, 46, 43, 13],⟨areaIndex (4,8,9),true,(150293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[4, 248, 270, 60, 44, 26, 0],⟨areaIndex (4,7,9),true,(203119/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(203119/1000000)⟩, ⟨areaIndex (4,8,9),true,(150293/1000000)⟩, ⟨areaIndex (2,4,8),true,(143067/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(127541/200000)⟩, ⟨areaIndex (0,8,9),false,(3129/5000)⟩, ⟨areaIndex (0,2,8),false,(157397/250000)⟩,
   ⟨areaIndex (3,4,5),false,(304133/1000000)⟩, ⟨areaIndex (1,2,5),true,(145351/1000000)⟩, ⟨areaIndex (0,2,5),true,(111469/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(131399/200000)⟩, ⟨areaIndex (0,1,4),false,(685037/1000000)⟩, ⟨areaIndex (4,5,9),true,(68601/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[60, 242, 271, 273, 40, 245, 46],⟨areaIndex (3,8,9),true,(137169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,2, false⟩,[235, 1, 271, 275, 282, 30],⟨areaIndex (0,2,7),true,(103883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[236, 2, 272, 276, 236],⟨areaIndex (0,4,7),false,(292009/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[7, 22, 273, 274, 289, 40, 269],⟨areaIndex (1,2,7),true,(62721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[7, 253, 264, 0, 40, 262, 250],⟨areaIndex (3,4,7),true,(129077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[237, 18, 28, 268, 271, 261, 38],⟨areaIndex (2,7,9),true,(112279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[238, 250, 30, 22, 13, 203],⟨areaIndex (2,5,8),false,(549789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[59, 25, 267, 270, 290, 24, 32],⟨areaIndex (0,5,7),true,(1573/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[205, 252, 22, 29, 16, 25],⟨areaIndex (0,5,8),true,(100241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[206, 253, 23, 30, 37, 241],⟨areaIndex (1,3,8),false,(283151/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[207, 254, 24, 31, 17, 54],⟨areaIndex (1,5,8),true,(115383/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[208, 255, 25, 32, 266, 258],⟨areaIndex (4,5,8),true,(20007/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(20007/200000)⟩, ⟨areaIndex (1,5,8),true,(115383/500000)⟩, ⟨areaIndex (1,3,8),false,(283151/500000)⟩,
   ⟨areaIndex (0,5,8),true,(100241/1000000)⟩, ⟨areaIndex (0,5,7),true,(1573/12500)⟩, ⟨areaIndex (2,5,8),false,(549789/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(112279/1000000)⟩, ⟨areaIndex (3,4,7),true,(129077/1000000)⟩, ⟨areaIndex (1,2,7),true,(62721/500000)⟩,
   ⟨areaIndex (0,4,7),false,(292009/500000)⟩, ⟨areaIndex (0,2,7),true,(103883/1000000)⟩, ⟨areaIndex (3,8,9),true,(137169/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[241, 24, 264, 59, 207, 18],⟨areaIndex (3,4,7),false,(13671/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[242, 1, 27, 15, 299, 55, 296],⟨areaIndex (0,1,8),true,(89901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 34, 263, 266, 269, 16],⟨areaIndex (2,4,7),true,(70797/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 35, 264, 267, 271, 47, 14],⟨areaIndex (3,7,9),true,(17411/125000)⟩⟩,
   .regular ⟨.polynomial 53,[258, 35],⟨areaIndex (0,4,9),true,(34747/50000)⟩⟩, .regular ⟨.polynomial 54,[277, 37],⟨areaIndex (1,3,5),true,(86933/125000)⟩⟩,
   .regular ⟨.polynomial 31,[267, 36],⟨areaIndex (2,3,5),true,(695913/1000000)⟩⟩, .regular ⟨.polynomial 32,[5, 292, 280],⟨areaIndex (0,1,4),true,(182901/500000)⟩⟩,
   .regular ⟨.polynomial 60,[297, 11, 264],⟨areaIndex (0,3,5),true,(286241/1000000)⟩⟩, .regular ⟨.polynomial 34,[299, 291, 5],⟨areaIndex (0,3,9),true,(40661/125000)⟩⟩,
   .regular ⟨.polynomial 55,[14, 292, 261],⟨areaIndex (0,5,9),true,(1949/6250)⟩⟩, .regular ⟨.polynomial 35,[19, 285, 8],⟨areaIndex (1,2,4),true,(90009/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(90009/250000)⟩, ⟨areaIndex (0,5,9),true,(1949/6250)⟩, ⟨areaIndex (0,3,9),true,(40661/125000)⟩,
   ⟨areaIndex (0,3,5),true,(286241/1000000)⟩, ⟨areaIndex (0,1,4),true,(182901/500000)⟩, ⟨areaIndex (2,3,5),true,(695913/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(86933/125000)⟩, ⟨areaIndex (0,4,9),true,(34747/50000)⟩, ⟨areaIndex (3,7,9),true,(17411/125000)⟩,
   ⟨areaIndex (2,4,7),true,(70797/500000)⟩, ⟨areaIndex (0,1,8),true,(89901/500000)⟩, ⟨areaIndex (3,4,7),false,(13671/50000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 36,[20, 284, 273],⟨areaIndex (1,2,8),true,(155721/500000)⟩⟩, .regular ⟨.polynomial 37,[288, 287, 20],⟨areaIndex (1,3,4),true,(315077/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[287, 15, 14],⟨areaIndex (1,4,5),true,(423801/1000000)⟩⟩, .regular ⟨.polynomial 39,[289, 49, 27],⟨areaIndex (1,4,9),true,(206161/500000)⟩⟩,
   .regular ⟨.polynomial 40,[280, 22, 267],⟨areaIndex (2,5,9),true,(298279/1000000)⟩⟩, .regular ⟨.polynomial 41,[273, 28, 267],⟨areaIndex (3,5,9),true,(323169/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[316, 13, 10, 59, 265],⟨areaIndex (0,1,9),true,(113303/1000000)⟩⟩, .regular ⟨.polynomial 7,[317, 58, 312, 297, 264],⟨areaIndex (0,2,9),true,(48191/500000)⟩⟩,
   .regular ⟨.polynomial 43,[8, 288, 298, 290, 230],⟨areaIndex (1,2,3),true,(72707/500000)⟩⟩, .regular ⟨.polynomial 9,[291, 4, 289, 288, 230],⟨areaIndex (2,4,9),true,(13763/125000)⟩⟩,
   .regular ⟨.polynomial 56,[307, 6, 17, 295, 44],⟨areaIndex (4,8,9),true,(1879/12500)⟩⟩, .regular ⟨.polynomial 61,[43, 279, 14, 49, 232],⟨areaIndex (0,5,8),true,(6269/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(6269/62500)⟩, ⟨areaIndex (4,8,9),true,(1879/12500)⟩, ⟨areaIndex (2,4,9),true,(13763/125000)⟩,
   ⟨areaIndex (1,2,3),true,(72707/500000)⟩, ⟨areaIndex (0,2,9),true,(48191/500000)⟩, ⟨areaIndex (0,1,9),true,(113303/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(323169/1000000)⟩, ⟨areaIndex (2,5,9),true,(298279/1000000)⟩, ⟨areaIndex (1,4,9),true,(206161/500000)⟩,
   ⟨areaIndex (1,4,5),true,(423801/1000000)⟩, ⟨areaIndex (1,3,4),true,(315077/1000000)⟩, ⟨areaIndex (1,2,8),true,(155721/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 11,[43, 280, 18, 50, 233],⟨areaIndex (1,5,8),true,(230837/1000000)⟩⟩, .regular ⟨.polynomial 45,[300, 37, 299, 21, 24],⟨areaIndex (1,7,9),true,(7279/62500)⟩⟩,
   .regular ⟨.polynomial 62,[19, 299, 282, 14, 52, 12, 269],⟨areaIndex (2,3,8),true,(53011/250000)⟩⟩, .regular ⟨.polynomial 49,[291, 300, 288, 12, 53, 301, 272],⟨areaIndex (5,7,8),true,(957/10000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 311, 23, 289, 8, 282, 275],⟨areaIndex (7,8,9),true,(95093/1000000)⟩⟩, .regular ⟨.polynomial 18,[299, 1, 288, 290, 22, 283, 270],⟨areaIndex (3,7,8),true,(1201/12500)⟩⟩,
   .regular ⟨.polynomial 50,[319, 6, 286],⟨areaIndex (0,3,5),true,(8947/31250)⟩⟩, .regular ⟨.polynomial 22,[306, 303, 1],⟨areaIndex (1,3,8),true,(1763/6250)⟩⟩,
   .regular ⟨.polynomial 23,[306, 6, 44],⟨areaIndex (1,4,9),true,(412583/1000000)⟩⟩, .regular ⟨.polynomial 51,[297, 294, 5],⟨areaIndex (2,5,8),true,(2817/10000)⟩⟩,
   .regular ⟨.polynomial 25,[34, 288, 6],⟨areaIndex (4,5,7),true,(57747/200000)⟩⟩, .regular ⟨.polynomial 57,[35, 12, 285],⟨areaIndex (4,5,9),true,(68671/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(68671/200000)⟩, ⟨areaIndex (4,5,7),true,(57747/200000)⟩, ⟨areaIndex (2,5,8),true,(2817/10000)⟩,
   ⟨areaIndex (1,4,9),true,(412583/1000000)⟩, ⟨areaIndex (1,3,8),true,(1763/6250)⟩, ⟨areaIndex (0,3,5),true,(8947/31250)⟩,
   ⟨areaIndex (3,7,8),true,(1201/12500)⟩, ⟨areaIndex (7,8,9),true,(95093/1000000)⟩, ⟨areaIndex (5,7,8),true,(957/10000)⟩,
   ⟨areaIndex (2,3,8),true,(53011/250000)⟩, ⟨areaIndex (1,7,9),true,(7279/62500)⟩, ⟨areaIndex (1,5,8),true,(230837/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 27,[22],⟨areaIndex (0,1,4),false,(684923/1000000)⟩⟩, .regular ⟨.polynomial 58,[1],⟨areaIndex (2,5,9),false,(131329/200000)⟩⟩,
   .support 59 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [27, 0] ⟨areaIndex (0,2,5),true,(4467/40000)⟩, .regular ⟨.polynomial 52,[18],⟨areaIndex (1,2,5),true,(72707/500000)⟩⟩,
   .regular ⟨.polynomial 29,[33],⟨areaIndex (3,4,5),false,(304087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[4, 314, 326, 39, 339, 288],⟨areaIndex (0,2,8),false,(314773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 315, 327, 40, 23, 288],⟨areaIndex (0,8,9),false,(31287/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[6, 316, 328, 41, 292, 288],⟨areaIndex (1,2,8),false,(318841/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 317, 329, 42, 337, 32],⟨areaIndex (2,4,8),true,(71559/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 318, 330, 43, 40, 12],⟨areaIndex (4,8,9),true,(150381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[4, 307, 329, 56, 41, 24, 0],⟨areaIndex (4,7,9),true,(40629/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[56, 301, 330, 332, 37, 304, 43],⟨areaIndex (3,8,9),true,(1717/12500)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(1717/12500)⟩, ⟨areaIndex (4,7,9),true,(40629/200000)⟩, ⟨areaIndex (4,8,9),true,(150381/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(71559/500000)⟩, ⟨areaIndex (1,2,8),false,(318841/500000)⟩, ⟨areaIndex (0,8,9),false,(31287/50000)⟩,
   ⟨areaIndex (0,2,8),false,(314773/500000)⟩, ⟨areaIndex (3,4,5),false,(304087/1000000)⟩, ⟨areaIndex (1,2,5),true,(72707/500000)⟩,
   ⟨areaIndex (0,2,5),true,(4467/40000)⟩, ⟨areaIndex (2,5,9),false,(131329/200000)⟩, ⟨areaIndex (0,1,4),false,(684923/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,0,2, false⟩,[294, 1, 330, 334, 341, 28],⟨areaIndex (0,2,7),true,(25971/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[295, 2, 331, 335, 295],⟨areaIndex (0,4,7),false,(72999/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[7, 21, 332, 333, 348, 37, 328],⟨areaIndex (1,2,7),true,(25093/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[7, 312, 323, 0, 37, 321, 309],⟨areaIndex (3,4,7),true,(25819/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[296, 308, 27, 20, 12, 261],⟨areaIndex (2,5,8),false,(68721/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[55, 23, 325, 328, 348, 22, 29],⟨areaIndex (0,5,7),true,(15743/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[263, 310, 20, 27, 15, 23],⟨areaIndex (0,5,8),true,(25093/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[264, 311, 21, 28, 34, 299],⟨areaIndex (1,3,8),false,(566201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[265, 312, 22, 29, 16, 50],⟨areaIndex (1,5,8),true,(23091/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[266, 313, 23, 30, 324, 316],⟨areaIndex (4,5,8),true,(25011/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[299, 23, 322, 55, 265, 17],⟨areaIndex (3,4,7),false,(68353/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[300, 1, 25, 14, 357, 51, 354],⟨areaIndex (0,1,8),true,(180171/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(180171/1000000)⟩, ⟨areaIndex (3,4,7),false,(68353/250000)⟩, ⟨areaIndex (4,5,8),true,(25011/250000)⟩,
   ⟨areaIndex (1,5,8),true,(23091/100000)⟩, ⟨areaIndex (1,3,8),false,(566201/1000000)⟩, ⟨areaIndex (0,5,8),true,(25093/250000)⟩,
   ⟨areaIndex (0,5,7),true,(15743/125000)⟩, ⟨areaIndex (2,5,8),false,(68721/125000)⟩, ⟨areaIndex (3,4,7),true,(25819/200000)⟩,
   ⟨areaIndex (1,2,7),true,(25093/200000)⟩, ⟨areaIndex (0,4,7),false,(72999/125000)⟩, ⟨areaIndex (0,2,7),true,(25971/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 32, 321, 324, 327, 15],⟨areaIndex (2,4,7),true,(17701/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 33, 322, 325, 329, 43, 13],⟨areaIndex (3,7,9),true,(139439/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[316, 33],⟨areaIndex (0,4,9),true,(694943/1000000)⟩⟩, .regular ⟨.polynomial 54,[335, 35],⟨areaIndex (1,3,5),true,(13911/20000)⟩⟩,
   .regular ⟨.polynomial 31,[325, 34],⟨areaIndex (2,3,5),true,(69593/100000)⟩⟩, .regular ⟨.polynomial 32,[5, 350, 338],⟨areaIndex (0,1,4),true,(366171/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[355, 11, 322],⟨areaIndex (0,3,5),true,(71593/250000)⟩⟩, .regular ⟨.polynomial 34,[357, 349, 5],⟨areaIndex (0,3,9),true,(325439/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[14, 350, 319],⟨areaIndex (0,5,9),true,(38993/125000)⟩⟩, .regular ⟨.polynomial 35,[18, 343, 8],⟨areaIndex (1,2,4),true,(360073/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 342, 331],⟨areaIndex (1,2,8),true,(62293/200000)⟩⟩, .regular ⟨.polynomial 37,[346, 345, 19],⟨areaIndex (1,3,4),true,(63019/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(63019/200000)⟩, ⟨areaIndex (1,2,8),true,(62293/200000)⟩, ⟨areaIndex (1,2,4),true,(360073/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(38993/125000)⟩, ⟨areaIndex (0,3,9),true,(325439/1000000)⟩, ⟨areaIndex (0,3,5),true,(71593/250000)⟩,
   ⟨areaIndex (0,1,4),true,(366171/1000000)⟩, ⟨areaIndex (2,3,5),true,(69593/100000)⟩, ⟨areaIndex (1,3,5),true,(13911/20000)⟩,
   ⟨areaIndex (0,4,9),true,(694943/1000000)⟩, ⟨areaIndex (3,7,9),true,(139439/1000000)⟩, ⟨areaIndex (2,4,7),true,(17701/125000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 38,[345, 15, 14],⟨areaIndex (1,4,5),true,(211977/500000)⟩⟩, .regular ⟨.polynomial 39,[347, 47, 26],⟨areaIndex (1,4,9),true,(412609/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[330, 26, 324],⟨areaIndex (3,5,9),true,(2021/6250)⟩⟩, .regular ⟨.polynomial 4,[373, 12, 9, 55, 322],⟨areaIndex (0,1,9),true,(1771/15625)⟩⟩,
   .regular ⟨.polynomial 43,[6, 344, 354, 346, 286],⟨areaIndex (1,2,3),true,(5817/40000)⟩⟩, .regular ⟨.polynomial 56,[362, 3, 14, 350, 40],⟨areaIndex (4,8,9),true,(30077/200000)⟩⟩,
   .regular ⟨.polynomial 61,[39, 334, 11, 44, 287],⟨areaIndex (0,5,8),true,(100393/1000000)⟩⟩, .regular ⟨.polynomial 11,[39, 335, 15, 45, 288],⟨areaIndex (1,5,8),true,(230937/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[355, 33, 354, 18, 21],⟨areaIndex (1,7,9),true,(7283/62500)⟩⟩, .regular ⟨.polynomial 62,[16, 354, 337, 11, 47, 9, 324],⟨areaIndex (2,3,8),true,(106043/500000)⟩⟩,
   .regular ⟨.polynomial 49,[346, 355, 343, 9, 48, 356, 327],⟨areaIndex (5,7,8),true,(95729/1000000)⟩⟩, .regular ⟨.polynomial 17,[61, 366, 20, 344, 63, 337, 330],⟨areaIndex (7,8,9),true,(47547/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(47547/500000)⟩, ⟨areaIndex (5,7,8),true,(95729/1000000)⟩, ⟨areaIndex (2,3,8),true,(106043/500000)⟩,
   ⟨areaIndex (1,7,9),true,(7283/62500)⟩, ⟨areaIndex (1,5,8),true,(230937/1000000)⟩, ⟨areaIndex (0,5,8),true,(100393/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(30077/200000)⟩, ⟨areaIndex (1,2,3),true,(5817/40000)⟩, ⟨areaIndex (0,1,9),true,(1771/15625)⟩,
   ⟨areaIndex (3,5,9),true,(2021/6250)⟩, ⟨areaIndex (1,4,9),true,(412609/1000000)⟩, ⟨areaIndex (1,4,5),true,(211977/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 18,[354, 1, 343, 345, 19, 338, 325],⟨areaIndex (3,7,8),true,(19217/200000)⟩⟩, .regular ⟨.polynomial 50,[374, 6, 341],⟨areaIndex (0,3,5),true,(286393/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[361, 358, 1],⟨areaIndex (1,3,8),true,(56417/200000)⟩⟩, .regular ⟨.polynomial 23,[361, 6, 40],⟨areaIndex (1,4,9),true,(412673/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[352, 349, 5],⟨areaIndex (2,5,8),true,(281729/1000000)⟩⟩, .regular ⟨.polynomial 25,[31, 343, 6],⟨areaIndex (4,5,7),true,(288773/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[32, 12, 340],⟨areaIndex (4,5,9),true,(343429/1000000)⟩⟩, .regular ⟨.polynomial 27,[19],⟨areaIndex (0,1,4),false,(136981/200000)⟩⟩,
   .regular ⟨.polynomial 58,[1],⟨areaIndex (2,5,9),false,(656571/1000000)⟩⟩, .support 59 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [24, 0] ⟨areaIndex (0,2,5),true,(22347/200000)⟩,
   .regular ⟨.polynomial 52,[17],⟨areaIndex (1,2,5),true,(5817/40000)⟩⟩, .regular ⟨.polynomial 29,[30],⟨areaIndex (3,4,5),false,(30407/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(30407/100000)⟩, ⟨areaIndex (1,2,5),true,(5817/40000)⟩, ⟨areaIndex (0,2,5),true,(22347/200000)⟩,
   ⟨areaIndex (2,5,9),false,(656571/1000000)⟩, ⟨areaIndex (0,1,4),false,(136981/200000)⟩, ⟨areaIndex (4,5,9),true,(343429/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(288773/1000000)⟩, ⟨areaIndex (2,5,8),true,(281729/1000000)⟩, ⟨areaIndex (1,4,9),true,(412673/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(56417/200000)⟩, ⟨areaIndex (0,3,5),true,(286393/1000000)⟩, ⟨areaIndex (3,7,8),true,(19217/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[4, 369, 381, 36, 394, 343],⟨areaIndex (0,2,8),false,(629539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 370, 382, 37, 21, 343],⟨areaIndex (0,8,9),false,(9777/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[6, 371, 383, 38, 347, 343],⟨areaIndex (1,2,8),false,(637679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 372, 384, 39, 392, 29],⟨areaIndex (2,4,8),true,(143127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 373, 385, 40, 37, 12],⟨areaIndex (4,8,9),true,(150397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[4, 362, 384, 52, 38, 79, 0],⟨areaIndex (4,7,9),true,(203149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[52, 356, 385, 387, 34, 359, 40],⟨areaIndex (3,8,9),true,(13741/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[349, 1, 385, 389, 349],⟨areaIndex (0,4,7),false,(145997/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[6, 20, 386, 387, 402, 33, 382],⟨areaIndex (1,2,7),true,(125469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[6, 366, 377, 0, 33, 375, 363],⟨areaIndex (3,4,7),true,(64549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[350, 362, 26, 19, 11, 315],⟨areaIndex (2,5,8),false,(274881/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[51, 22, 379, 382, 402, 21, 28],⟨areaIndex (0,5,7),true,(125979/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(125979/1000000)⟩, ⟨areaIndex (2,5,8),false,(274881/500000)⟩, ⟨areaIndex (3,4,7),true,(64549/500000)⟩,
   ⟨areaIndex (1,2,7),true,(125469/1000000)⟩, ⟨areaIndex (0,4,7),false,(145997/250000)⟩, ⟨areaIndex (3,8,9),true,(13741/100000)⟩,
   ⟨areaIndex (4,7,9),true,(203149/1000000)⟩, ⟨areaIndex (4,8,9),true,(150397/1000000)⟩, ⟨areaIndex (2,4,8),true,(143127/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(637679/1000000)⟩, ⟨areaIndex (0,8,9),false,(9777/15625)⟩, ⟨areaIndex (0,2,8),false,(629539/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[317, 364, 19, 26, 14, 22],⟨areaIndex (0,5,8),true,(20083/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[318, 365, 20, 27, 32, 353],⟨areaIndex (1,3,8),false,(566169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[319, 366, 21, 28, 15, 46],⟨areaIndex (1,5,8),true,(2887/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[320, 367, 22, 29, 378, 370],⟨areaIndex (4,5,8),true,(100047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[353, 22, 376, 51, 319, 16],⟨areaIndex (3,4,7),false,(27341/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[354, 1, 24, 13, 411, 47, 408],⟨areaIndex (0,1,8),true,(90149/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 31, 375, 378, 381, 14],⟨areaIndex (2,4,7),true,(141611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 32, 376, 379, 383, 40, 12],⟨areaIndex (3,7,9),true,(139481/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[370, 32],⟨areaIndex (0,4,9),true,(21717/31250)⟩⟩, .regular ⟨.polynomial 54,[389, 34],⟨areaIndex (1,3,5),true,(695579/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[379, 33],⟨areaIndex (2,3,5),true,(139187/200000)⟩⟩, .regular ⟨.polynomial 32,[5, 404, 392],⟨areaIndex (0,1,4),true,(183149/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(183149/500000)⟩, ⟨areaIndex (2,3,5),true,(139187/200000)⟩, ⟨areaIndex (1,3,5),true,(695579/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(21717/31250)⟩, ⟨areaIndex (3,7,9),true,(139481/1000000)⟩, ⟨areaIndex (2,4,7),true,(141611/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(90149/500000)⟩, ⟨areaIndex (3,4,7),false,(27341/100000)⟩, ⟨areaIndex (4,5,8),true,(100047/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(2887/12500)⟩, ⟨areaIndex (1,3,8),false,(566169/1000000)⟩, ⟨areaIndex (0,5,8),true,(20083/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 60,[409, 11, 376],⟨areaIndex (0,3,5),true,(57283/200000)⟩⟩, .regular ⟨.polynomial 34,[411, 403, 5],⟨areaIndex (0,3,9),true,(325481/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[14, 404, 373],⟨areaIndex (0,5,9),true,(311979/1000000)⟩⟩, .regular ⟨.polynomial 35,[18, 397, 8],⟨areaIndex (1,2,4),true,(4501/12500)⟩⟩,
   .regular ⟨.polynomial 36,[19, 396, 385],⟨areaIndex (1,2,8),true,(311469/1000000)⟩⟩, .regular ⟨.polynomial 37,[400, 399, 19],⟨areaIndex (1,3,4),true,(157549/500000)⟩⟩,
   .regular ⟨.polynomial 38,[399, 15, 14],⟨areaIndex (1,4,5),true,(424007/1000000)⟩⟩, .regular ⟨.polynomial 39,[401, 46, 25],⟨areaIndex (1,4,9),true,(412677/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[384, 25, 378],⟨areaIndex (3,5,9),true,(32341/100000)⟩⟩, .regular ⟨.polynomial 4,[427, 12, 9, 109, 376],⟨areaIndex (0,1,9),true,(56679/500000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 398, 408, 400, 340],⟨areaIndex (1,2,3),true,(145427/1000000)⟩⟩, .regular ⟨.polynomial 56,[416, 3, 14, 404, 39],⟨areaIndex (4,8,9),true,(75199/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(75199/500000)⟩, ⟨areaIndex (1,2,3),true,(145427/1000000)⟩, ⟨areaIndex (0,1,9),true,(56679/500000)⟩,
   ⟨areaIndex (3,5,9),true,(32341/100000)⟩, ⟨areaIndex (1,4,9),true,(412677/1000000)⟩, ⟨areaIndex (1,4,5),true,(424007/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(157549/500000)⟩, ⟨areaIndex (1,2,8),true,(311469/1000000)⟩, ⟨areaIndex (1,2,4),true,(4501/12500)⟩,
   ⟨areaIndex (0,5,9),true,(311979/1000000)⟩, ⟨areaIndex (0,3,9),true,(325481/1000000)⟩, ⟨areaIndex (0,3,5),true,(57283/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 61,[38, 388, 11, 43, 341],⟨areaIndex (0,5,8),true,(50211/500000)⟩⟩, .regular ⟨.polynomial 11,[38, 389, 15, 44, 342],⟨areaIndex (1,5,8),true,(230969/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[409, 32, 408, 18, 21],⟨areaIndex (1,7,9),true,(23309/200000)⟩⟩, .regular ⟨.polynomial 62,[16, 408, 391, 11, 46, 9, 378],⟨areaIndex (2,3,8),true,(212099/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[400, 409, 397, 9, 47, 410, 381],⟨areaIndex (5,7,8),true,(95739/1000000)⟩⟩, .regular ⟨.polynomial 18,[407, 0, 396, 398, 18, 391, 378],⟨areaIndex (3,7,8),true,(96087/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[427, 5, 394],⟨areaIndex (0,3,5),true,(143211/500000)⟩⟩, .regular ⟨.polynomial 22,[414, 411, 1],⟨areaIndex (1,3,8),true,(282087/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[414, 5, 38],⟨areaIndex (1,4,9),true,(206347/500000)⟩⟩, .regular ⟨.polynomial 51,[405, 402, 4],⟨areaIndex (2,5,8),true,(281739/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[30, 396, 5],⟨areaIndex (4,5,7),true,(144393/500000)⟩⟩, .regular ⟨.polynomial 57,[31, 11, 393],⟨areaIndex (4,5,9),true,(68689/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(68689/200000)⟩, ⟨areaIndex (4,5,7),true,(144393/500000)⟩, ⟨areaIndex (2,5,8),true,(281739/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(206347/500000)⟩, ⟨areaIndex (1,3,8),true,(282087/1000000)⟩, ⟨areaIndex (0,3,5),true,(143211/500000)⟩,
   ⟨areaIndex (3,7,8),true,(96087/1000000)⟩, ⟨areaIndex (5,7,8),true,(95739/1000000)⟩, ⟨areaIndex (2,3,8),true,(212099/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(23309/200000)⟩, ⟨areaIndex (1,5,8),true,(230969/1000000)⟩, ⟨areaIndex (0,5,8),true,(50211/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 27,[18],⟨areaIndex (0,1,4),false,(342451/500000)⟩⟩, .regular ⟨.polynomial 58,[1],⟨areaIndex (2,5,9),false,(131311/200000)⟩⟩,
   .support 59 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [23, 0] ⟨areaIndex (0,2,5),true,(13969/125000)⟩, .regular ⟨.polynomial 52,[16],⟨areaIndex (1,2,5),true,(145427/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[29],⟨areaIndex (3,4,5),false,(60813/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[4, 422, 434, 35, 447, 396],⟨areaIndex (0,2,8),false,(314769/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 423, 435, 36, 20, 396],⟨areaIndex (0,8,9),false,(25029/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[6, 424, 436, 37, 444, 27],⟨areaIndex (2,4,8),true,(143129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[7, 425, 437, 38, 35, 11],⟨areaIndex (4,8,9),true,(150401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[3, 414, 436, 104, 36, 131, 0],⟨areaIndex (4,7,9),true,(4063/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[50, 408, 437, 439, 32, 411, 38],⟨areaIndex (3,8,9),true,(8589/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[4, 71, 437, 438, 453, 30, 433],⟨areaIndex (1,2,7),true,(12547/100000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(12547/100000)⟩, ⟨areaIndex (3,8,9),true,(8589/62500)⟩, ⟨areaIndex (4,7,9),true,(4063/20000)⟩,
   ⟨areaIndex (4,8,9),true,(150401/1000000)⟩, ⟨areaIndex (2,4,8),true,(143129/1000000)⟩, ⟨areaIndex (0,8,9),false,(25029/40000)⟩,
   ⟨areaIndex (0,2,8),false,(314769/500000)⟩, ⟨areaIndex (3,4,5),false,(60813/200000)⟩, ⟨areaIndex (1,2,5),true,(145427/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(13969/125000)⟩, ⟨areaIndex (2,5,9),false,(131311/200000)⟩, ⟨areaIndex (0,1,4),false,(342451/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[400, 412, 22, 16, 8, 365],⟨areaIndex (2,5,8),false,(1718/3125)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[47, 19, 429, 432, 452, 18, 24],⟨areaIndex (0,5,7),true,(125991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[367, 414, 16, 22, 11, 19],⟨areaIndex (0,5,8),true,(100429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[368, 415, 17, 23, 11, 41],⟨areaIndex (1,5,8),true,(230977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[369, 416, 18, 24, 427, 419],⟨areaIndex (4,5,8),true,(6253/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[402, 18, 425, 46, 368, 12],⟨areaIndex (3,4,7),false,(273409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[403, 1, 20, 10, 460, 42, 457],⟨areaIndex (0,1,8),true,(90171/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 26, 424, 427, 430, 11],⟨areaIndex (2,4,7),true,(35403/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[7, 27, 425, 428, 432, 35, 9],⟨areaIndex (3,7,9),true,(34873/250000)⟩⟩, .regular ⟨.polynomial 54,[437, 28],⟨areaIndex (1,3,5),true,(695589/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[427, 28],⟨areaIndex (2,3,5),true,(695937/1000000)⟩⟩, .regular ⟨.polynomial 60,[456, 8, 423],⟨areaIndex (0,3,5),true,(286429/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(286429/1000000)⟩, ⟨areaIndex (2,3,5),true,(695937/1000000)⟩, ⟨areaIndex (1,3,5),true,(695589/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(34873/250000)⟩, ⟨areaIndex (2,4,7),true,(35403/250000)⟩, ⟨areaIndex (0,1,8),true,(90171/500000)⟩,
   ⟨areaIndex (3,4,7),false,(273409/1000000)⟩, ⟨areaIndex (4,5,8),true,(6253/62500)⟩, ⟨areaIndex (1,5,8),true,(230977/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(100429/1000000)⟩, ⟨areaIndex (0,5,7),true,(125991/1000000)⟩, ⟨areaIndex (2,5,8),false,(1718/3125)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 55,[10, 450, 419],⟨areaIndex (0,5,9),true,(311991/1000000)⟩⟩, .regular ⟨.polynomial 35,[13, 443, 5],⟨areaIndex (1,2,4),true,(180041/500000)⟩⟩,
   .regular ⟨.polynomial 38,[443, 10, 9],⟨areaIndex (1,4,5),true,(16961/40000)⟩⟩, .regular ⟨.polynomial 63,[10, 18, 421],⟨areaIndex (4,5,9),true,(343449/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[25, 428, 4, 30, 381],⟨areaIndex (0,5,8),true,(100431/1000000)⟩⟩, .regular ⟨.polynomial 45,[448, 19, 447, 8, 11],⟨areaIndex (1,7,9),true,(116549/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[7, 447, 430, 4, 32, 48, 417],⟨areaIndex (2,3,8),true,(212103/1000000)⟩⟩, .regular ⟨.polynomial 49,[439, 448, 436, 4, 33, 449, 420],⟨areaIndex (5,7,8),true,(47871/500000)⟩⟩,
   .regular ⟨.polynomial 18,[446, 0, 435, 437, 9, 430, 417],⟨areaIndex (3,7,8),true,(12011/125000)⟩⟩, .regular ⟨.polynomial 50,[466, 4, 433],⟨areaIndex (0,3,5),true,(286431/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[452, 4, 24],⟨areaIndex (1,4,9),true,(412699/1000000)⟩⟩, .regular ⟨.polynomial 51,[443, 440, 3],⟨areaIndex (2,5,8),true,(140871/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(140871/500000)⟩, ⟨areaIndex (1,4,9),true,(412699/1000000)⟩, ⟨areaIndex (0,3,5),true,(286431/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(12011/125000)⟩, ⟨areaIndex (5,7,8),true,(47871/500000)⟩, ⟨areaIndex (2,3,8),true,(212103/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(116549/1000000)⟩, ⟨areaIndex (0,5,8),true,(100431/1000000)⟩, ⟨areaIndex (4,5,9),true,(343449/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(16961/40000)⟩, ⟨areaIndex (1,2,4),true,(180041/500000)⟩, ⟨areaIndex (0,5,9),true,(311991/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 58,[8],⟨areaIndex (2,5,9),false,(656551/1000000)⟩⟩, .support 59 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [12, 0] ⟨areaIndex (0,2,5),true,(55879/500000)⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[37, 455, 467, 19, 65, 3],⟨areaIndex (4,8,9),true,(75201/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[392, 439, 3, 8, 1, 5],⟨areaIndex (0,5,8),true,(100433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[393, 440, 4, 9, 53, 428],⟨areaIndex (1,3,8),false,(283077/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[394, 441, 5, 10, 37, 19],⟨areaIndex (1,5,8),true,(115491/500000)⟩⟩,
   .regular ⟨.polynomial 54,[458, 10],⟨areaIndex (1,3,5),true,(86949/125000)⟩⟩, .regular ⟨.polynomial 31,[448, 10],⟨areaIndex (2,3,5),true,(347969/500000)⟩⟩,
   .regular ⟨.polynomial 60,[477, 4, 444],⟨areaIndex (0,3,5),true,(286433/1000000)⟩⟩, .regular ⟨.polynomial 38,[462, 3, 28],⟨areaIndex (1,4,5),true,(42403/100000)⟩⟩,
   .regular ⟨.polynomial 63,[29, 7, 440],⟨areaIndex (4,5,9),true,(6869/20000)⟩⟩, .regular ⟨.polynomial 61,[9, 447, 2, 11, 400],⟨areaIndex (0,5,8),true,(50217/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(50217/500000)⟩, ⟨areaIndex (4,5,9),true,(6869/20000)⟩, ⟨areaIndex (1,4,5),true,(42403/100000)⟩,
   ⟨areaIndex (0,3,5),true,(286433/1000000)⟩, ⟨areaIndex (2,3,5),true,(347969/500000)⟩, ⟨areaIndex (1,3,5),true,(86949/125000)⟩,
   ⟨areaIndex (1,5,8),true,(115491/500000)⟩, ⟨areaIndex (1,3,8),false,(283077/500000)⟩, ⟨areaIndex (0,5,8),true,(100433/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(75201/500000)⟩, ⟨areaIndex (0,2,5),true,(55879/500000)⟩, ⟨areaIndex (2,5,9),false,(656551/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 62,[4, 465, 448, 22, 12, 66, 435],⟨areaIndex (2,3,8),true,(26513/125000)⟩⟩, .regular ⟨.polynomial 49,[457, 466, 454, 3, 13, 467, 438],⟨areaIndex (5,7,8),true,(95743/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[483, 2, 450],⟨areaIndex (0,3,5),true,(143217/500000)⟩⟩, .regular ⟨.polynomial 51,[459, 456, 1],⟨areaIndex (2,5,8),true,(281743/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[5],⟨areaIndex (2,5,9),false,(13131/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[12, 20, 469, 472, 492, 2, 5],⟨areaIndex (0,5,7),true,(25199/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[407, 454, 2, 5, 50, 11],⟨areaIndex (1,5,8),true,(28873/125000)⟩⟩, .regular ⟨.polynomial 55,[1, 481, 450],⟨areaIndex (0,5,9),true,(62399/200000)⟩⟩,
   .regular ⟨.polynomial 38,[473, 1, 39],⟨areaIndex (1,4,5),true,(13251/31250)⟩⟩, .regular ⟨.polynomial 49,[465, 474, 462, 0, 5, 475, 446],⟨areaIndex (5,7,8),true,(1496/15625)⟩⟩,
   .regular ⟨.polynomial 51,[466, 463, 0],⟨areaIndex (2,5,8),true,(17609/62500)⟩⟩, .support 59 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [3, 6] ⟨areaIndex (0,2,5),true,(1397/12500)⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(1397/12500)⟩, ⟨areaIndex (2,5,8),true,(17609/62500)⟩, ⟨areaIndex (5,7,8),true,(1496/15625)⟩,
   ⟨areaIndex (1,4,5),true,(13251/31250)⟩, ⟨areaIndex (0,5,9),true,(62399/200000)⟩, ⟨areaIndex (1,5,8),true,(28873/125000)⟩,
   ⟨areaIndex (0,5,7),true,(25199/200000)⟩, ⟨areaIndex (2,5,9),false,(13131/20000)⟩, ⟨areaIndex (2,5,8),true,(281743/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(143217/500000)⟩, ⟨areaIndex (5,7,8),true,(95743/1000000)⟩, ⟨areaIndex (2,3,8),true,(26513/125000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[413, 460, 1, 11, 0, 9],⟨areaIndex (0,5,8),true,(20087/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(20087/200000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(20087/200000)⟩, ⟨areaIndex (0,5,9),true,(62399/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state37.contains) = true := by decide +kernel
  intro e he
  exact hb38 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmppmmppmStage0
