module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmppmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmppmmpStage0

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
   Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true, Bracket.fact (1,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(366603561979/500000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(952140991/1000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,5,7),false,(694055795049/1000000000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(376630269989/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (366603561979/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 1 2 4 5 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 8 2 4 5 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 4 0 3 5 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 4 0 5 7 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 5 8 0 2 4 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 8 0 2 4 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,1,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,2,4,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,2,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,2,4,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,3,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (2,4,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (2,5,8,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (4,5,7,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (4,7,8,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def terms31 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation35 : Relation := .fan (0,1,4) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,3,4) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,5,9) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,2,4) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,5,9) 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (3,5,9) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (3,8,9) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 2 4 3 5 7 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 5 8 0 1 2 4

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 5 9 0 2 4 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 7 8 2 3 4 5

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,1,4,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,4,7,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (0,5,8,9)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (2,5,7,8)

def clause51 : Clause := [(relation51.index facts false).getD []]

def terms52 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation53 : Relation := .fan (4,8,9) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 5 9 2 4 7 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def terms55 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation56 : Relation := .six 1 8 2 3 5 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (1,5,8,9)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 5 9 1 2 4 7

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 5 9 2 3 4 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 7 9 0 3 4 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,2,3,7)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (0,3,7,9)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (0,5,7,8)

def clause63 : Clause := [(relation63.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   clause31_holds S hbox hs,
   clause32_holds S hbox hs,
   clause33_holds S hs,
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   clause52_holds S hs,
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 44, 26],⟨areaIndex (0,2,7),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 44, 14],⟨areaIndex (0,8,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 28, 25],⟨areaIndex (4,5,7),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 28, 25],⟨areaIndex (4,5,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[56, 49, 54, 53, 12],⟨areaIndex (0,2,5),true,(19433/200000)⟩⟩, .regular ⟨.polynomial 5,[57, 29, 54, 42, 9],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 6,[55, 29, 1, 32, 7],⟨areaIndex (0,2,7),true,(114943/500000)⟩⟩, .regular ⟨.polynomial 7,[37, 30, 36, 33, 8],⟨areaIndex (2,3,7),true,(11069/100000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 29, 36, 35, 10],⟨areaIndex (2,4,9),true,(51243/500000)⟩⟩, .regular ⟨.polynomial 9,[54, 35, 53, 36, 16],⟨areaIndex (4,5,7),true,(114723/500000)⟩⟩,
   .regular ⟨.polynomial 10,[54, 1, 52, 36, 17],⟨areaIndex (4,7,9),true,(52823/500000)⟩⟩, .regular ⟨.polynomial 11,[40, 21, 33, 28, 11],⟨areaIndex (3,5,8),true,(24683/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(24683/200000)⟩, ⟨areaIndex (4,7,9),true,(52823/500000)⟩, ⟨areaIndex (4,5,7),true,(114723/500000)⟩,
   ⟨areaIndex (2,4,9),true,(51243/500000)⟩, ⟨areaIndex (2,3,7),true,(11069/100000)⟩, ⟨areaIndex (0,2,7),true,(114943/500000)⟩,
   ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (0,2,5),true,(19433/200000)⟩, ⟨areaIndex (4,5,8),false,(509577/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(509577/1000000)⟩, ⟨areaIndex (0,8,9),false,(508137/1000000)⟩, ⟨areaIndex (0,2,7),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[46, 35, 44, 38, 9],⟨areaIndex (1,2,7),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 13,[59, 26, 56, 28, 11],⟨areaIndex (3,4,8),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 14,[39, 24, 36, 27, 10],⟨areaIndex (2,8,9),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 15,[5, 67, 38, 66, 41, 65, 16],⟨areaIndex (0,1,7),true,(122313/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[43, 54, 39, 59, 42, 56, 13],⟨areaIndex (0,2,8),true,(194549/1000000)⟩⟩, .regular ⟨.polynomial 17,[65, 43, 58, 47, 64, 44, 24],⟨areaIndex (3,5,7),true,(70061/500000)⟩⟩,
   .regular ⟨.polynomial 18,[59, 9, 29, 67, 57, 44, 19],⟨areaIndex (0,7,9),true,(135079/1000000)⟩⟩, .regular ⟨.polynomial 19,[68, 31, 45, 59, 63, 41, 18],⟨areaIndex (4,5,8),true,(194549/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[69, 29, 11, 58, 14, 34, 26],⟨areaIndex (2,7,8),true,(5883/62500)⟩⟩, .regular ⟨.polynomial 21,[5, 68, 57],⟨areaIndex (0,1,3),true,(308313/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[29, 15, 48],⟨areaIndex (0,4,7),false,(558691/1000000)⟩⟩, .regular ⟨.polynomial 23,[30, 6, 66],⟨areaIndex (2,4,8),false,(148507/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(148507/250000)⟩, ⟨areaIndex (0,4,7),false,(558691/1000000)⟩, ⟨areaIndex (0,1,3),true,(308313/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(5883/62500)⟩, ⟨areaIndex (4,5,8),true,(194549/1000000)⟩, ⟨areaIndex (0,7,9),true,(135079/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(70061/500000)⟩, ⟨areaIndex (0,2,8),true,(194549/1000000)⟩, ⟨areaIndex (0,1,7),true,(122313/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(101837/1000000)⟩, ⟨areaIndex (3,4,8),true,(51063/500000)⟩, ⟨areaIndex (1,2,7),true,(101837/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[70, 67, 10],⟨areaIndex (0,3,4),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 25,[12, 59, 51],⟨areaIndex (1,2,4),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[18, 5, 42],⟨areaIndex (2,3,8),true,(148909/500000)⟩⟩, .regular ⟨.polynomial 27,[53, 6, 41],⟨areaIndex (2,4,8),true,(4377/15625)⟩⟩,
   .regular ⟨.polynomial 28,[50, 13, 38],⟨areaIndex (2,5,9),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 29,[19, 18, 40],⟨areaIndex (4,5,9),true,(107023/250000)⟩⟩,
   .regular ⟨.polynomial 30,[44, 19, 39],⟨areaIndex (4,8,9),true,(145823/500000)⟩⟩, .regular ⟨.polynomial 31,[58],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 32,[2],⟨areaIndex (2,5,9),false,(142977/250000)⟩⟩, .regular ⟨.polynomial 32,[4],⟨areaIndex (4,5,9),false,(712163/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[54],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 33,[64],⟨areaIndex (3,4,5),false,(153/500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (4,5,9),false,(712163/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(142977/250000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (4,8,9),true,(145823/500000)⟩,
   ⟨areaIndex (4,5,9),true,(107023/250000)⟩, ⟨areaIndex (2,5,9),true,(287837/1000000)⟩, ⟨areaIndex (2,4,8),true,(4377/15625)⟩,
   ⟨areaIndex (2,3,8),true,(148909/500000)⟩, ⟨areaIndex (1,2,4),true,(287837/1000000)⟩, ⟨areaIndex (0,3,4),true,(144063/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[63],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[14, 51, 75, 80, 79, 18],⟨areaIndex (0,8,9),true,(17251/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[15, 52, 76, 81, 90, 12, 25],⟨areaIndex (1,2,8),true,(126903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[44, 51, 77, 79, 14, 59, 58],⟨areaIndex (3,4,8),true,(23829/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[43, 28, 71, 75, 77, 68, 11],⟨areaIndex (2,8,9),true,(147899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[6, 29, 63, 14, 93, 19, 91],⟨areaIndex (0,1,8),true,(115077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[43, 22, 64, 14, 5, 6],⟨areaIndex (3,4,8),false,(6843/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[19, 57, 22, 69, 71, 61, 58],⟨areaIndex (3,7,9),true,(122119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[11, 54, 3, 66, 45, 35],⟨areaIndex (2,4,8),false,(578199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[12, 55, 4, 67, 13, 11],⟨areaIndex (4,8,9),false,(530309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[0, 55, 35, 60, 20, 7, 83],⟨areaIndex (1,2,7),true,(66961/500000)⟩⟩, .regular ⟨.polynomial 35,[5, 90, 80],⟨areaIndex (0,1,4),true,(301077/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(301077/1000000)⟩, ⟨areaIndex (1,2,7),true,(66961/500000)⟩, ⟨areaIndex (4,8,9),false,(530309/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(578199/1000000)⟩, ⟨areaIndex (3,7,9),true,(122119/1000000)⟩, ⟨areaIndex (3,4,8),false,(6843/25000)⟩,
   ⟨areaIndex (0,1,8),true,(115077/1000000)⟩, ⟨areaIndex (2,8,9),true,(147899/1000000)⟩, ⟨areaIndex (3,4,8),true,(23829/200000)⟩,
   ⟨areaIndex (1,2,8),true,(126903/1000000)⟩, ⟨areaIndex (0,8,9),true,(17251/125000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 36,[94, 91, 8],⟨areaIndex (0,3,4),true,(61029/200000)⟩⟩, .regular ⟨.polynomial 37,[89, 11, 59],⟨areaIndex (0,5,9),true,(40501/125000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 84, 76],⟨areaIndex (1,2,4),true,(159961/500000)⟩⟩, .regular ⟨.polynomial 39,[73, 10, 61],⟨areaIndex (2,5,9),true,(333899/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[34, 8, 63],⟨areaIndex (3,5,9),true,(355241/1000000)⟩⟩, .regular ⟨.polynomial 41,[69, 9, 62],⟨areaIndex (3,8,9),true,(308119/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[106, 45, 103, 91, 58],⟨areaIndex (0,2,9),true,(95469/1000000)⟩⟩, .regular ⟨.polynomial 8,[85, 3, 83, 82, 20],⟨areaIndex (2,4,9),true,(22951/200000)⟩⟩,
   .regular ⟨.polynomial 10,[100, 0, 98, 82, 63],⟨areaIndex (4,7,9),true,(109529/1000000)⟩⟩, .regular ⟨.polynomial 11,[86, 67, 79, 4, 24],⟨areaIndex (3,5,8),true,(8531/50000)⟩⟩,
   .regular ⟨.polynomial 42,[104, 91, 101, 93, 15],⟨areaIndex (0,1,8),true,(126391/1000000)⟩⟩, .regular ⟨.polynomial 43,[105, 39, 102, 1, 16],⟨areaIndex (0,5,8),true,(124071/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(124071/1000000)⟩, ⟨areaIndex (0,1,8),true,(126391/1000000)⟩, ⟨areaIndex (3,5,8),true,(8531/50000)⟩,
   ⟨areaIndex (4,7,9),true,(109529/1000000)⟩, ⟨areaIndex (2,4,9),true,(22951/200000)⟩, ⟨areaIndex (0,2,9),true,(95469/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(308119/1000000)⟩, ⟨areaIndex (3,5,9),true,(355241/1000000)⟩, ⟨areaIndex (2,5,9),true,(333899/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(159961/500000)⟩, ⟨areaIndex (0,5,9),true,(40501/125000)⟩, ⟨areaIndex (0,3,4),true,(61029/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 13,[106, 29, 103, 6, 17],⟨areaIndex (0,8,9),true,(101889/500000)⟩⟩, .regular ⟨.polynomial 44,[73, 91, 77, 88, 3, 87, 16],⟨areaIndex (3,5,7),true,(39529/250000)⟩⟩,
   .regular ⟨.polynomial 45,[114, 42, 11, 2, 14, 84, 69],⟨areaIndex (1,5,8),true,(9731/100000)⟩⟩, .regular ⟨.polynomial 19,[112, 75, 89, 3, 107, 85, 62],⟨areaIndex (4,5,8),true,(10011/50000)⟩⟩,
   .regular ⟨.polynomial 46,[113, 75, 90, 14, 108, 12, 30],⟨areaIndex (0,2,7),true,(263749/1000000)⟩⟩, .regular ⟨.polynomial 20,[114, 74, 9, 103, 10, 79, 71],⟨areaIndex (2,7,8),true,(19109/200000)⟩⟩,
   .regular ⟨.polynomial 47,[96, 78, 86, 0, 93, 82, 31],⟨areaIndex (4,7,8),true,(93099/1000000)⟩⟩, .regular ⟨.polynomial 48,[8, 110, 100],⟨areaIndex (0,1,4),true,(312391/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[111, 106, 1],⟨areaIndex (0,4,7),true,(279099/1000000)⟩⟩, .regular ⟨.polynomial 50,[9, 8, 79],⟨areaIndex (0,5,9),true,(420849/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[96, 4, 3],⟨areaIndex (2,4,8),true,(70411/250000)⟩⟩, .regular ⟨.polynomial 51,[93, 5, 83],⟨areaIndex (2,5,7),true,(56309/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(56309/200000)⟩, ⟨areaIndex (2,4,8),true,(70411/250000)⟩, ⟨areaIndex (0,5,9),true,(420849/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(279099/1000000)⟩, ⟨areaIndex (0,1,4),true,(312391/1000000)⟩, ⟨areaIndex (4,7,8),true,(93099/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(19109/200000)⟩, ⟨areaIndex (0,2,7),true,(263749/1000000)⟩, ⟨areaIndex (4,5,8),true,(10011/50000)⟩,
   ⟨areaIndex (1,5,8),true,(9731/100000)⟩, ⟨areaIndex (3,5,7),true,(39529/250000)⟩, ⟨areaIndex (0,8,9),true,(101889/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 29,[62, 15, 83],⟨areaIndex (4,5,9),true,(17279/40000)⟩⟩, .regular ⟨.polynomial 30,[6, 16, 82],⟨areaIndex (4,8,9),true,(73907/250000)⟩⟩,
   .regular ⟨.polynomial 32,[1],⟨areaIndex (2,5,9),false,(22721/40000)⟩⟩, .regular ⟨.polynomial 32,[23],⟨areaIndex (4,5,9),false,(666101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[83, 102, 7, 11, 83],⟨areaIndex (0,2,7),false,(254739/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[84, 103, 8, 12, 122, 104],⟨areaIndex (4,5,7),true,(57381/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[85, 104, 9, 13, 120, 22],⟨areaIndex (4,7,9),true,(54771/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[85, 5, 18, 122, 131, 28, 116],⟨areaIndex (1,2,8),true,(145539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[86, 6, 19, 123, 87, 24],⟨areaIndex (2,4,8),false,(143047/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[86, 93, 119, 21, 32, 101, 100],⟨areaIndex (3,4,8),true,(60713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[85, 24, 19, 117, 119, 110, 30],⟨areaIndex (2,8,9),true,(80439/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[2, 16, 17, 109, 111, 101, 29],⟨areaIndex (3,7,9),true,(31991/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(31991/250000)⟩, ⟨areaIndex (2,8,9),true,(80439/500000)⟩, ⟨areaIndex (3,4,8),true,(60713/500000)⟩,
   ⟨areaIndex (2,4,8),false,(143047/250000)⟩, ⟨areaIndex (1,2,8),true,(145539/1000000)⟩, ⟨areaIndex (4,7,9),true,(54771/500000)⟩,
   ⟨areaIndex (4,5,7),true,(57381/250000)⟩, ⟨areaIndex (0,2,7),false,(254739/500000)⟩, ⟨areaIndex (4,5,9),false,(666101/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(22721/40000)⟩, ⟨areaIndex (4,8,9),true,(73907/250000)⟩, ⟨areaIndex (4,5,9),true,(17279/40000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[9, 94, 1, 106, 52, 8],⟨areaIndex (4,8,9),false,(249043/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[9, 96, 6, 7, 9],⟨areaIndex (4,5,7),false,(463559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[1, 95, 7, 19, 35, 6, 123],⟨areaIndex (1,2,7),true,(36731/250000)⟩⟩, .regular ⟨.polynomial 52,[125, 21],⟨areaIndex (0,2,4),true,(139079/200000)⟩⟩,
   .regular ⟨.polynomial 36,[134, 131, 6],⟨areaIndex (0,3,4),true,(153713/500000)⟩⟩, .regular ⟨.polynomial 38,[2, 123, 115],⟨areaIndex (1,2,4),true,(83231/250000)⟩⟩,
   .regular ⟨.polynomial 39,[112, 7, 100],⟨areaIndex (2,5,9),true,(173439/500000)⟩⟩, .regular ⟨.polynomial 40,[29, 7, 102],⟨areaIndex (3,5,9),true,(9477/25000)⟩⟩,
   .regular ⟨.polynomial 41,[108, 8, 101],⟨areaIndex (3,8,9),true,(78491/250000)⟩⟩, .regular ⟨.polynomial 53,[26, 14, 102],⟨areaIndex (4,8,9),true,(295641/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[124, 3, 122, 121, 59],⟨areaIndex (2,4,9),true,(2329/20000)⟩⟩, .regular ⟨.polynomial 10,[26, 0, 137, 121, 102],⟨areaIndex (4,7,9),true,(55039/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(55039/500000)⟩, ⟨areaIndex (2,4,9),true,(2329/20000)⟩, ⟨areaIndex (4,8,9),true,(295641/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(78491/250000)⟩, ⟨areaIndex (3,5,9),true,(9477/25000)⟩, ⟨areaIndex (2,5,9),true,(173439/500000)⟩,
   ⟨areaIndex (1,2,4),true,(83231/250000)⟩, ⟨areaIndex (0,3,4),true,(153713/500000)⟩, ⟨areaIndex (0,2,4),true,(139079/200000)⟩,
   ⟨areaIndex (1,2,7),true,(36731/250000)⟩, ⟨areaIndex (4,5,7),false,(463559/1000000)⟩, ⟨areaIndex (4,8,9),false,(249043/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 11,[125, 106, 118, 4, 21],⟨areaIndex (3,5,8),true,(17569/100000)⟩⟩, .regular ⟨.polynomial 43,[143, 33, 140, 0, 54],⟨areaIndex (0,5,8),true,(3193/25000)⟩⟩,
   .regular ⟨.polynomial 13,[144, 4, 141, 5, 55],⟨areaIndex (0,8,9),true,(207121/1000000)⟩⟩, .regular ⟨.polynomial 16,[126, 137, 27, 142, 125, 1, 13],⟨areaIndex (0,2,8),true,(110669/500000)⟩⟩,
   .regular ⟨.polynomial 44,[112, 130, 116, 127, 3, 126, 19],⟨areaIndex (3,5,7),true,(160601/1000000)⟩⟩, .regular ⟨.polynomial 45,[153, 37, 11, 3, 33, 123, 108],⟨areaIndex (1,5,8),true,(102309/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[14, 114, 128, 4, 33, 124, 25],⟨areaIndex (4,5,8),true,(201197/1000000)⟩⟩, .regular ⟨.polynomial 46,[15, 114, 129, 33, 34, 12, 27],⟨areaIndex (0,2,7),true,(301191/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[130, 114, 37, 13, 33, 115, 28],⟨areaIndex (2,7,8),true,(100789/1000000)⟩⟩, .regular ⟨.polynomial 47,[135, 117, 125, 0, 132, 121, 70],⟨areaIndex (4,7,8),true,(23409/250000)⟩⟩,
   .regular ⟨.polynomial 23,[113, 6, 149],⟨areaIndex (2,4,8),false,(567239/1000000)⟩⟩, .regular ⟨.polynomial 49,[150, 145, 1],⟨areaIndex (0,4,7),true,(69909/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(69909/250000)⟩, ⟨areaIndex (2,4,8),false,(567239/1000000)⟩, ⟨areaIndex (4,7,8),true,(23409/250000)⟩,
   ⟨areaIndex (2,7,8),true,(100789/1000000)⟩, ⟨areaIndex (0,2,7),true,(301191/1000000)⟩, ⟨areaIndex (4,5,8),true,(201197/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(102309/1000000)⟩, ⟨areaIndex (3,5,7),true,(160601/1000000)⟩, ⟨areaIndex (0,2,8),true,(110669/500000)⟩,
   ⟨areaIndex (0,8,9),true,(207121/1000000)⟩, ⟨areaIndex (0,5,8),true,(3193/25000)⟩, ⟨areaIndex (3,5,8),true,(17569/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 50,[10, 9, 118],⟨areaIndex (0,5,9),true,(427841/1000000)⟩⟩, .regular ⟨.polynomial 27,[135, 4, 3],⟨areaIndex (2,4,8),true,(11497/40000)⟩⟩,
   .regular ⟨.polynomial 51,[132, 5, 122],⟨areaIndex (2,5,7),true,(286789/1000000)⟩⟩, .regular ⟨.polynomial 29,[33, 15, 122],⟨areaIndex (4,5,9),true,(216301/500000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 16, 121],⟨areaIndex (4,8,9),true,(148357/500000)⟩⟩, .regular ⟨.polynomial 32,[1],⟨areaIndex (2,5,9),false,(283699/500000)⟩⟩,
   .regular ⟨.polynomial 32,[23],⟨areaIndex (4,5,9),false,(326561/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[122, 141, 7, 11, 122],⟨areaIndex (0,2,7),false,(508941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[123, 142, 8, 12, 161, 143],⟨areaIndex (4,5,7),true,(229947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[124, 143, 9, 13, 159, 22],⟨areaIndex (4,7,9),true,(110149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[124, 5, 19, 161, 170, 28, 155],⟨areaIndex (1,2,8),true,(7473/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[124, 131, 157, 21, 30, 139, 138],⟨areaIndex (3,4,8),true,(30433/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(30433/250000)⟩, ⟨areaIndex (1,2,8),true,(7473/50000)⟩, ⟨areaIndex (4,7,9),true,(110149/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(229947/1000000)⟩, ⟨areaIndex (0,2,7),false,(508941/1000000)⟩, ⟨areaIndex (4,5,9),false,(326561/500000)⟩,
   ⟨areaIndex (2,5,9),false,(283699/500000)⟩, ⟨areaIndex (4,8,9),true,(148357/500000)⟩, ⟨areaIndex (4,5,9),true,(216301/500000)⟩,
   ⟨areaIndex (2,5,7),true,(286789/1000000)⟩, ⟨areaIndex (2,4,8),true,(11497/40000)⟩, ⟨areaIndex (0,5,9),true,(427841/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[123, 23, 18, 155, 157, 148, 29],⟨areaIndex (2,8,9),true,(32907/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[14, 15, 16, 147, 149, 139, 28],⟨areaIndex (3,7,9),true,(129227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[8, 132, 1, 144, 90, 7],⟨areaIndex (4,8,9),false,(61147/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[8, 134, 5, 6, 8],⟨areaIndex (4,5,7),false,(449973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[1, 133, 6, 18, 34, 5, 161],⟨areaIndex (1,2,7),true,(75663/500000)⟩⟩, .regular ⟨.polynomial 52,[163, 20],⟨areaIndex (0,2,4),true,(700639/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[172, 169, 6],⟨areaIndex (0,3,4),true,(76933/250000)⟩⟩, .regular ⟨.polynomial 38,[2, 161, 153],⟨areaIndex (1,2,4),true,(168663/500000)⟩⟩,
   .regular ⟨.polynomial 39,[150, 7, 138],⟨areaIndex (2,5,9),true,(70107/200000)⟩⟩, .regular ⟨.polynomial 40,[28, 7, 140],⟨areaIndex (3,5,9),true,(95707/250000)⟩⟩,
   .regular ⟨.polynomial 41,[146, 8, 139],⟨areaIndex (3,8,9),true,(315227/1000000)⟩⟩, .regular ⟨.polynomial 53,[25, 13, 140],⟨areaIndex (4,8,9),true,(59357/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(59357/200000)⟩, ⟨areaIndex (3,8,9),true,(315227/1000000)⟩, ⟨areaIndex (3,5,9),true,(95707/250000)⟩,
   ⟨areaIndex (2,5,9),true,(70107/200000)⟩, ⟨areaIndex (1,2,4),true,(168663/500000)⟩, ⟨areaIndex (0,3,4),true,(76933/250000)⟩,
   ⟨areaIndex (0,2,4),true,(700639/1000000)⟩, ⟨areaIndex (1,2,7),true,(75663/500000)⟩, ⟨areaIndex (4,5,7),false,(449973/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(61147/125000)⟩, ⟨areaIndex (3,7,9),true,(129227/1000000)⟩, ⟨areaIndex (2,8,9),true,(32907/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 8,[162, 3, 160, 159, 97],⟨areaIndex (2,4,9),true,(116927/1000000)⟩⟩, .regular ⟨.polynomial 10,[25, 0, 175, 159, 140],⟨areaIndex (4,7,9),true,(110301/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[163, 144, 156, 4, 20],⟨areaIndex (3,5,8),true,(88249/500000)⟩⟩, .regular ⟨.polynomial 43,[181, 32, 178, 0, 92],⟨areaIndex (0,5,8),true,(64163/500000)⟩⟩,
   .regular ⟨.polynomial 13,[182, 4, 179, 5, 93],⟨areaIndex (0,8,9),true,(207939/1000000)⟩⟩, .regular ⟨.polynomial 16,[164, 175, 26, 180, 163, 1, 13],⟨areaIndex (0,2,8),true,(22923/100000)⟩⟩,
   .regular ⟨.polynomial 44,[150, 168, 154, 165, 3, 164, 31],⟨areaIndex (3,5,7),true,(32427/200000)⟩⟩, .regular ⟨.polynomial 45,[191, 36, 11, 3, 71, 161, 146],⟨areaIndex (1,5,8),true,(51641/500000)⟩⟩,
   .regular ⟨.polynomial 19,[14, 152, 166, 4, 32, 162, 24],⟨areaIndex (4,5,8),true,(202577/1000000)⟩⟩, .regular ⟨.polynomial 46,[15, 152, 167, 32, 33, 12, 26],⟨areaIndex (0,2,7),true,(31077/100000)⟩⟩,
   .regular ⟨.polynomial 54,[168, 152, 36, 13, 32, 153, 27],⟨areaIndex (2,7,8),true,(13053/125000)⟩⟩, .regular ⟨.polynomial 47,[173, 155, 163, 0, 170, 159, 108],⟨areaIndex (4,7,8),true,(94009/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(94009/1000000)⟩, ⟨areaIndex (2,7,8),true,(13053/125000)⟩, ⟨areaIndex (0,2,7),true,(31077/100000)⟩,
   ⟨areaIndex (4,5,8),true,(202577/1000000)⟩, ⟨areaIndex (1,5,8),true,(51641/500000)⟩, ⟨areaIndex (3,5,7),true,(32427/200000)⟩,
   ⟨areaIndex (0,2,8),true,(22923/100000)⟩, ⟨areaIndex (0,8,9),true,(207939/1000000)⟩, ⟨areaIndex (0,5,8),true,(64163/500000)⟩,
   ⟨areaIndex (3,5,8),true,(88249/500000)⟩, ⟨areaIndex (4,7,9),true,(110301/1000000)⟩, ⟨areaIndex (2,4,9),true,(116927/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 22,[151, 2, 170],⟨areaIndex (0,4,7),false,(477807/1000000)⟩⟩, .regular ⟨.polynomial 23,[152, 7, 188],⟨areaIndex (2,4,8),false,(559347/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[189, 184, 2],⟨areaIndex (0,4,7),true,(280009/1000000)⟩⟩, .regular ⟨.polynomial 50,[11, 10, 157],⟨areaIndex (0,5,9),true,(85853/200000)⟩⟩,
   .regular ⟨.polynomial 27,[174, 5, 4],⟨areaIndex (2,4,8),true,(291433/1000000)⟩⟩, .regular ⟨.polynomial 51,[171, 6, 161],⟨areaIndex (2,5,7),true,(36303/125000)⟩⟩,
   .regular ⟨.polynomial 29,[33, 16, 161],⟨areaIndex (4,5,9),true,(13539/31250)⟩⟩, .regular ⟨.polynomial 32,[0],⟨areaIndex (2,5,9),false,(17711/31250)⟩⟩,
   .regular ⟨.polynomial 32,[23],⟨areaIndex (4,5,9),false,(129893/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[160, 179, 6, 11, 160],⟨areaIndex (0,2,7),false,(63571/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[161, 180, 7, 12, 199, 181],⟨areaIndex (4,5,7),true,(230241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[162, 181, 8, 13, 197, 22],⟨areaIndex (4,7,9),true,(2207/20000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(2207/20000)⟩, ⟨areaIndex (4,5,7),true,(230241/1000000)⟩, ⟨areaIndex (0,2,7),false,(63571/125000)⟩,
   ⟨areaIndex (4,5,9),false,(129893/200000)⟩, ⟨areaIndex (2,5,9),false,(17711/31250)⟩, ⟨areaIndex (4,5,9),true,(13539/31250)⟩,
   ⟨areaIndex (2,5,7),true,(36303/125000)⟩, ⟨areaIndex (2,4,8),true,(291433/1000000)⟩, ⟨areaIndex (0,5,9),true,(85853/200000)⟩,
   ⟨areaIndex (0,4,7),true,(280009/1000000)⟩, ⟨areaIndex (2,4,8),false,(559347/1000000)⟩, ⟨areaIndex (0,4,7),false,(477807/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[11, 12, 194, 199, 208, 28, 31],⟨areaIndex (1,2,8),true,(151907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[162, 169, 195, 21, 30, 177, 176],⟨areaIndex (3,4,8),true,(121773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[161, 23, 18, 193, 195, 186, 29],⟨areaIndex (2,8,9),true,(33113/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[13, 15, 16, 185, 187, 177, 28],⟨areaIndex (3,7,9),true,(32487/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[8, 170, 1, 182, 128, 7],⟨areaIndex (4,8,9),false,(486533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[8, 172, 5, 6, 8],⟨areaIndex (4,5,7),false,(89223/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[1, 171, 6, 18, 34, 5, 199],⟨areaIndex (1,2,7),true,(153063/1000000)⟩⟩, .regular ⟨.polynomial 52,[201, 20],⟨areaIndex (0,2,4),true,(352137/500000)⟩⟩,
   .regular ⟨.polynomial 36,[210, 207, 6],⟨areaIndex (0,3,4),true,(307773/1000000)⟩⟩, .regular ⟨.polynomial 38,[2, 199, 191],⟨areaIndex (1,2,4),true,(339063/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[188, 7, 176],⟨areaIndex (2,5,9),true,(70313/200000)⟩⟩, .regular ⟨.polynomial 40,[28, 7, 178],⟨areaIndex (3,5,9),true,(385083/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(385083/1000000)⟩, ⟨areaIndex (2,5,9),true,(70313/200000)⟩, ⟨areaIndex (1,2,4),true,(339063/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(307773/1000000)⟩, ⟨areaIndex (0,2,4),true,(352137/500000)⟩, ⟨areaIndex (1,2,7),true,(153063/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(89223/200000)⟩, ⟨areaIndex (4,8,9),false,(486533/1000000)⟩, ⟨areaIndex (3,7,9),true,(32487/250000)⟩,
   ⟨areaIndex (2,8,9),true,(33113/200000)⟩, ⟨areaIndex (3,4,8),true,(121773/1000000)⟩, ⟨areaIndex (1,2,8),true,(151907/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 41,[184, 8, 177],⟨areaIndex (3,8,9),true,(78987/250000)⟩⟩, .regular ⟨.polynomial 53,[25, 13, 178],⟨areaIndex (4,8,9),true,(297359/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[200, 3, 198, 197, 135],⟨areaIndex (2,4,9),true,(58531/500000)⟩⟩, .regular ⟨.polynomial 10,[24, 0, 213, 197, 178],⟨areaIndex (4,7,9),true,(110393/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[201, 182, 194, 4, 20],⟨areaIndex (3,5,8),true,(177069/1000000)⟩⟩, .regular ⟨.polynomial 43,[219, 32, 216, 0, 130],⟨areaIndex (0,5,8),true,(128989/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[220, 4, 217, 5, 131],⟨areaIndex (0,8,9),true,(208379/1000000)⟩⟩, .regular ⟨.polynomial 16,[202, 213, 25, 218, 201, 1, 13],⟨areaIndex (0,2,8),true,(232109/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[188, 206, 192, 203, 3, 202, 30],⟨areaIndex (3,5,7),true,(82259/500000)⟩⟩, .regular ⟨.polynomial 45,[229, 36, 11, 3, 109, 199, 184],⟨areaIndex (1,5,8),true,(20787/200000)⟩⟩,
   .regular ⟨.polynomial 19,[14, 190, 204, 4, 31, 200, 24],⟨areaIndex (4,5,8),true,(10179/50000)⟩⟩, .regular ⟨.polynomial 46,[15, 190, 205, 31, 32, 12, 26],⟨areaIndex (0,2,7),true,(313889/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(313889/1000000)⟩, ⟨areaIndex (4,5,8),true,(10179/50000)⟩, ⟨areaIndex (1,5,8),true,(20787/200000)⟩,
   ⟨areaIndex (3,5,7),true,(82259/500000)⟩, ⟨areaIndex (0,2,8),true,(232109/1000000)⟩, ⟨areaIndex (0,8,9),true,(208379/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(128989/1000000)⟩, ⟨areaIndex (3,5,8),true,(177069/1000000)⟩, ⟨areaIndex (4,7,9),true,(110393/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(58531/500000)⟩, ⟨areaIndex (4,8,9),true,(297359/1000000)⟩, ⟨areaIndex (3,8,9),true,(78987/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 54,[206, 190, 36, 13, 31, 191, 27],⟨areaIndex (2,7,8),true,(105937/1000000)⟩⟩, .regular ⟨.polynomial 47,[211, 193, 201, 0, 208, 197, 146],⟨areaIndex (4,7,8),true,(23541/250000)⟩⟩,
   .regular ⟨.polynomial 22,[189, 2, 208],⟨areaIndex (0,4,7),false,(7417/15625)⟩⟩, .regular ⟨.polynomial 23,[190, 7, 226],⟨areaIndex (2,4,8),false,(139117/250000)⟩⟩,
   .regular ⟨.polynomial 49,[227, 222, 2],⟨areaIndex (0,4,7),true,(70041/250000)⟩⟩, .regular ⟨.polynomial 50,[11, 10, 195],⟨areaIndex (0,5,9),true,(13449/31250)⟩⟩,
   .regular ⟨.polynomial 27,[212, 5, 4],⟨areaIndex (2,4,8),true,(293101/1000000)⟩⟩, .regular ⟨.polynomial 51,[209, 6, 199],⟨areaIndex (2,5,7),true,(291937/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[33, 16, 199],⟨areaIndex (4,5,9),true,(216817/500000)⟩⟩, .regular ⟨.polynomial 32,[0],⟨areaIndex (2,5,9),false,(283183/500000)⟩⟩,
   .regular ⟨.polynomial 32,[23],⟨areaIndex (4,5,9),false,(129687/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[198, 217, 6, 11, 198],⟨areaIndex (0,2,7),false,(508413/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(508413/1000000)⟩, ⟨areaIndex (4,5,9),false,(129687/200000)⟩, ⟨areaIndex (2,5,9),false,(283183/500000)⟩,
   ⟨areaIndex (4,5,9),true,(216817/500000)⟩, ⟨areaIndex (2,5,7),true,(291937/1000000)⟩, ⟨areaIndex (2,4,8),true,(293101/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(13449/31250)⟩, ⟨areaIndex (0,4,7),true,(70041/250000)⟩, ⟨areaIndex (2,4,8),false,(139117/250000)⟩,
   ⟨areaIndex (0,4,7),false,(7417/15625)⟩, ⟨areaIndex (4,7,8),true,(23541/250000)⟩, ⟨areaIndex (2,7,8),true,(105937/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[199, 218, 7, 12, 237, 219],⟨areaIndex (4,5,7),true,(230363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[200, 219, 8, 13, 235, 22],⟨areaIndex (4,7,9),true,(55207/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[11, 12, 232, 237, 246, 28, 31],⟨areaIndex (1,2,8),true,(6119/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[200, 207, 233, 21, 30, 215, 214],⟨areaIndex (3,4,8),true,(60889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[199, 23, 18, 231, 233, 224, 29],⟨areaIndex (2,8,9),true,(33171/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[13, 15, 16, 223, 225, 215, 28],⟨areaIndex (3,7,9),true,(6513/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[8, 208, 1, 220, 166, 7],⟨areaIndex (4,8,9),false,(48573/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[8, 210, 5, 6, 8],⟨areaIndex (4,5,7),false,(445021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[1, 209, 6, 18, 34, 5, 237],⟨areaIndex (1,2,7),true,(30749/200000)⟩⟩, .regular ⟨.polynomial 52,[239, 20],⟨areaIndex (0,2,4),true,(705787/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[20, 214],⟨areaIndex (2,4,5),true,(347007/500000)⟩⟩, .regular ⟨.polynomial 36,[249, 246, 7],⟨areaIndex (0,3,4),true,(153889/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(153889/500000)⟩, ⟨areaIndex (2,4,5),true,(347007/500000)⟩, ⟨areaIndex (0,2,4),true,(705787/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(30749/200000)⟩, ⟨areaIndex (4,5,7),false,(445021/1000000)⟩, ⟨areaIndex (4,8,9),false,(48573/100000)⟩,
   ⟨areaIndex (3,7,9),true,(6513/50000)⟩, ⟨areaIndex (2,8,9),true,(33171/200000)⟩, ⟨areaIndex (3,4,8),true,(60889/500000)⟩,
   ⟨areaIndex (1,2,8),true,(6119/40000)⟩, ⟨areaIndex (4,7,9),true,(55207/500000)⟩, ⟨areaIndex (4,5,7),true,(230363/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 38,[3, 238, 230],⟨areaIndex (1,2,4),true,(67949/200000)⟩⟩, .regular ⟨.polynomial 39,[227, 8, 215],⟨areaIndex (2,5,9),true,(70371/200000)⟩⟩,
   .regular ⟨.polynomial 40,[29, 8, 217],⟨areaIndex (3,5,9),true,(193889/500000)⟩⟩, .regular ⟨.polynomial 41,[223, 9, 216],⟨areaIndex (3,8,9),true,(15813/50000)⟩⟩,
   .regular ⟨.polynomial 53,[26, 14, 217],⟨areaIndex (4,8,9),true,(148789/500000)⟩⟩, .regular ⟨.polynomial 8,[239, 3, 237, 6, 174],⟨areaIndex (2,4,9),true,(117101/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[255, 236, 25, 7, 217],⟨areaIndex (4,5,7),true,(230367/1000000)⟩⟩, .regular ⟨.polynomial 10,[26, 1, 253, 237, 218],⟨areaIndex (4,7,9),true,(55213/500000)⟩⟩,
   .regular ⟨.polynomial 11,[241, 222, 234, 5, 22],⟨areaIndex (3,5,8),true,(177633/1000000)⟩⟩, .regular ⟨.polynomial 43,[259, 34, 256, 0, 170],⟨areaIndex (0,5,8),true,(64761/500000)⟩⟩,
   .regular ⟨.polynomial 13,[260, 5, 257, 6, 171],⟨areaIndex (0,8,9),true,(208559/1000000)⟩⟩, .regular ⟨.polynomial 16,[12, 253, 27, 258, 241, 1, 15],⟨areaIndex (0,2,8),true,(23311/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(23311/100000)⟩, ⟨areaIndex (0,8,9),true,(208559/1000000)⟩, ⟨areaIndex (0,5,8),true,(64761/500000)⟩,
   ⟨areaIndex (3,5,8),true,(177633/1000000)⟩, ⟨areaIndex (4,7,9),true,(55213/500000)⟩, ⟨areaIndex (4,5,7),true,(230367/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(117101/1000000)⟩, ⟨areaIndex (4,8,9),true,(148789/500000)⟩, ⟨areaIndex (3,8,9),true,(15813/50000)⟩,
   ⟨areaIndex (3,5,9),true,(193889/500000)⟩, ⟨areaIndex (2,5,9),true,(70371/200000)⟩, ⟨areaIndex (1,2,4),true,(67949/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 56,[9, 21, 10, 251, 244, 38, 181],⟨areaIndex (1,8,9),true,(184293/1000000)⟩⟩, .regular ⟨.polynomial 44,[229, 247, 233, 14, 4, 243, 33],⟨areaIndex (3,5,7),true,(33093/200000)⟩⟩,
   .regular ⟨.polynomial 45,[270, 39, 13, 4, 150, 240, 225],⟨areaIndex (1,5,8),true,(52173/500000)⟩⟩, .regular ⟨.polynomial 19,[17, 231, 245, 5, 34, 241, 27],⟨areaIndex (4,5,8),true,(51011/250000)⟩⟩,
   .regular ⟨.polynomial 46,[18, 231, 246, 34, 35, 14, 29],⟨areaIndex (0,2,7),true,(314973/1000000)⟩⟩, .regular ⟨.polynomial 54,[247, 231, 39, 15, 34, 232, 30],⟨areaIndex (2,7,8),true,(10647/100000)⟩⟩,
   .regular ⟨.polynomial 47,[252, 234, 242, 0, 19, 238, 187],⟨areaIndex (4,7,8),true,(4711/50000)⟩⟩, .regular ⟨.polynomial 22,[230, 2, 249],⟨areaIndex (0,4,7),false,(118401/250000)⟩⟩,
   .regular ⟨.polynomial 23,[231, 8, 267],⟨areaIndex (2,4,8),false,(555467/1000000)⟩⟩, .regular ⟨.polynomial 49,[268, 263, 2],⟨areaIndex (0,4,7),true,(14011/50000)⟩⟩,
   .regular ⟨.polynomial 50,[12, 11, 236],⟨areaIndex (0,5,9),true,(431081/1000000)⟩⟩, .regular ⟨.polynomial 57,[8, 10, 237],⟨areaIndex (1,5,9),true,(381639/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(381639/1000000)⟩, ⟨areaIndex (0,5,9),true,(431081/1000000)⟩, ⟨areaIndex (0,4,7),true,(14011/50000)⟩,
   ⟨areaIndex (2,4,8),false,(555467/1000000)⟩, ⟨areaIndex (0,4,7),false,(118401/250000)⟩, ⟨areaIndex (4,7,8),true,(4711/50000)⟩,
   ⟨areaIndex (2,7,8),true,(10647/100000)⟩, ⟨areaIndex (0,2,7),true,(314973/1000000)⟩, ⟨areaIndex (4,5,8),true,(51011/250000)⟩,
   ⟨areaIndex (1,5,8),true,(52173/500000)⟩, ⟨areaIndex (3,5,7),true,(33093/200000)⟩, ⟨areaIndex (1,8,9),true,(184293/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 27,[254, 6, 5],⟨areaIndex (2,4,8),true,(29369/100000)⟩⟩, .regular ⟨.polynomial 51,[251, 7, 241],⟨areaIndex (2,5,7),true,(29247/100000)⟩⟩,
   .regular ⟨.polynomial 29,[19, 18, 241],⟨areaIndex (4,5,9),true,(433793/1000000)⟩⟩, .regular ⟨.polynomial 31,[28],⟨areaIndex (2,4,9),false,(152993/500000)⟩⟩,
   .regular ⟨.polynomial 32,[1],⟨areaIndex (2,5,9),false,(566207/1000000)⟩⟩, .regular ⟨.polynomial 32,[27],⟨areaIndex (4,5,9),false,(129629/200000)⟩⟩,
   .regular ⟨.polynomial 34,[31],⟨areaIndex (2,3,4),false,(152993/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[242, 261, 9, 14, 242],⟨areaIndex (0,2,7),false,(508357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[243, 262, 10, 15, 281, 33],⟨areaIndex (4,5,7),true,(230411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[244, 263, 11, 16, 279, 27],⟨areaIndex (4,7,9),true,(110433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[14, 15, 276, 281, 290, 33, 37],⟨areaIndex (1,2,8),true,(7669/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[244, 251, 277, 25, 35, 259, 258],⟨areaIndex (3,4,8),true,(121779/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(121779/1000000)⟩, ⟨areaIndex (1,2,8),true,(7669/50000)⟩, ⟨areaIndex (4,7,9),true,(110433/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(230411/1000000)⟩, ⟨areaIndex (0,2,7),false,(508357/1000000)⟩, ⟨areaIndex (2,3,4),false,(152993/500000)⟩,
   ⟨areaIndex (4,5,9),false,(129629/200000)⟩, ⟨areaIndex (2,5,9),false,(566207/1000000)⟩, ⟨areaIndex (2,4,9),false,(152993/500000)⟩,
   ⟨areaIndex (4,5,9),true,(433793/1000000)⟩, ⟨areaIndex (2,5,7),true,(29247/100000)⟩, ⟨areaIndex (2,4,8),true,(29369/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[243, 27, 21, 275, 277, 268, 34],⟨areaIndex (2,8,9),true,(165937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[242, 21, 263, 12, 6, 205],⟨areaIndex (3,4,8),false,(68429/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[17, 19, 20, 268, 270, 260, 34],⟨areaIndex (3,7,9),true,(130379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[10, 253, 2, 265, 11, 9],⟨areaIndex (4,8,9),false,(485487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[10, 255, 6, 7, 10],⟨areaIndex (4,5,7),false,(55589/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[1, 254, 7, 22, 40, 6, 282],⟨areaIndex (1,2,7),true,(154001/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[284, 24],⟨areaIndex (0,2,4),true,(8829/12500)⟩⟩, .regular ⟨.polynomial 55,[24, 259],⟨areaIndex (2,4,5),true,(69407/100000)⟩⟩,
   .regular ⟨.polynomial 36,[294, 291, 8],⟨areaIndex (0,3,4),true,(307779/1000000)⟩⟩, .regular ⟨.polynomial 38,[3, 283, 275],⟨areaIndex (1,2,4),true,(340001/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[272, 9, 260],⟨areaIndex (2,5,9),true,(351937/1000000)⟩⟩, .regular ⟨.polynomial 40,[33, 8, 262],⟨areaIndex (3,5,9),true,(97211/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(97211/250000)⟩, ⟨areaIndex (2,5,9),true,(351937/1000000)⟩, ⟨areaIndex (1,2,4),true,(340001/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(307779/1000000)⟩, ⟨areaIndex (2,4,5),true,(69407/100000)⟩, ⟨areaIndex (0,2,4),true,(8829/12500)⟩,
   ⟨areaIndex (1,2,7),true,(154001/1000000)⟩, ⟨areaIndex (4,5,7),false,(55589/125000)⟩, ⟨areaIndex (4,8,9),false,(485487/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(130379/1000000)⟩, ⟨areaIndex (3,4,8),false,(68429/250000)⟩, ⟨areaIndex (2,8,9),true,(165937/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 41,[268, 9, 261],⟨areaIndex (3,8,9),true,(316379/1000000)⟩⟩, .regular ⟨.polynomial 53,[30, 15, 262],⟨areaIndex (4,8,9),true,(297653/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[284, 3, 282, 6, 219],⟨areaIndex (2,4,9),true,(117117/1000000)⟩⟩, .regular ⟨.polynomial 9,[300, 281, 29, 7, 262],⟨areaIndex (4,5,7),true,(230429/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[30, 1, 298, 282, 263],⟨areaIndex (4,7,9),true,(110439/1000000)⟩⟩, .regular ⟨.polynomial 11,[286, 267, 279, 5, 24],⟨areaIndex (3,5,8),true,(88929/500000)⟩⟩,
   .regular ⟨.polynomial 42,[304, 291, 301, 293, 16],⟨areaIndex (0,1,8),true,(126393/1000000)⟩⟩, .regular ⟨.polynomial 43,[305, 39, 302, 1, 17],⟨areaIndex (0,5,8),true,(64879/500000)⟩⟩,
   .regular ⟨.polynomial 13,[306, 6, 303, 7, 18],⟨areaIndex (0,8,9),true,(52157/250000)⟩⟩, .regular ⟨.polynomial 16,[13, 299, 31, 304, 287, 1, 16],⟨areaIndex (0,2,8),true,(58361/250000)⟩⟩,
   .regular ⟨.polynomial 56,[10, 23, 11, 297, 290, 43, 227],⟨areaIndex (1,8,9),true,(184713/1000000)⟩⟩, .regular ⟨.polynomial 44,[275, 293, 279, 15, 5, 289, 38],⟨areaIndex (3,5,7),true,(165811/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(165811/1000000)⟩, ⟨areaIndex (1,8,9),true,(184713/1000000)⟩, ⟨areaIndex (0,2,8),true,(58361/250000)⟩,
   ⟨areaIndex (0,8,9),true,(52157/250000)⟩, ⟨areaIndex (0,5,8),true,(64879/500000)⟩, ⟨areaIndex (0,1,8),true,(126393/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(88929/500000)⟩, ⟨areaIndex (4,7,9),true,(110439/1000000)⟩, ⟨areaIndex (4,5,7),true,(230429/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(117117/1000000)⟩, ⟨areaIndex (4,8,9),true,(297653/1000000)⟩, ⟨areaIndex (3,8,9),true,(316379/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 45,[316, 44, 14, 4, 196, 286, 271],⟨areaIndex (1,5,8),true,(26131/250000)⟩⟩, .regular ⟨.polynomial 19,[18, 277, 291, 5, 39, 287, 29],⟨areaIndex (4,5,8),true,(102109/500000)⟩⟩,
   .regular ⟨.polynomial 46,[19, 277, 292, 39, 40, 15, 32],⟨areaIndex (0,2,7),true,(157679/500000)⟩⟩, .regular ⟨.polynomial 58,[17, 278, 293, 39, 301, 16, 33],⟨areaIndex (1,2,7),true,(154043/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[294, 278, 45, 17, 39, 279, 34],⟨areaIndex (2,7,8),true,(21329/200000)⟩⟩, .regular ⟨.polynomial 47,[299, 281, 289, 0, 21, 285, 234],⟨areaIndex (4,7,8),true,(23561/250000)⟩⟩,
   .regular ⟨.polynomial 48,[11, 313, 303],⟨areaIndex (0,1,4),true,(312393/1000000)⟩⟩, .regular ⟨.polynomial 22,[278, 4, 297],⟨areaIndex (0,4,7),false,(473219/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[279, 10, 315],⟨areaIndex (2,4,8),false,(555133/1000000)⟩⟩, .regular ⟨.polynomial 49,[316, 311, 3],⟨areaIndex (0,4,7),true,(70061/250000)⟩⟩,
   .regular ⟨.polynomial 50,[14, 13, 284],⟨areaIndex (0,5,9),true,(215693/500000)⟩⟩, .regular ⟨.polynomial 25,[7, 309, 301],⟨areaIndex (1,2,4),true,(340043/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(340043/1000000)⟩, ⟨areaIndex (0,5,9),true,(215693/500000)⟩, ⟨areaIndex (0,4,7),true,(70061/250000)⟩,
   ⟨areaIndex (2,4,8),false,(555133/1000000)⟩, ⟨areaIndex (0,4,7),false,(473219/1000000)⟩, ⟨areaIndex (0,1,4),true,(312393/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(23561/250000)⟩, ⟨areaIndex (2,7,8),true,(21329/200000)⟩, ⟨areaIndex (1,2,7),true,(154043/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(157679/500000)⟩, ⟨areaIndex (4,5,8),true,(102109/500000)⟩, ⟨areaIndex (1,5,8),true,(26131/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 57,[11, 13, 286],⟨areaIndex (1,5,9),true,(382237/1000000)⟩⟩, .regular ⟨.polynomial 27,[303, 8, 7],⟨areaIndex (2,4,8),true,(293889/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[300, 9, 290],⟨areaIndex (2,5,7),true,(58529/200000)⟩⟩, .regular ⟨.polynomial 29,[23, 22, 290],⟨areaIndex (4,5,9),true,(108467/250000)⟩⟩,
   .regular ⟨.polynomial 31,[32],⟨areaIndex (2,4,9),false,(30593/100000)⟩⟩, .regular ⟨.polynomial 32,[1],⟨areaIndex (2,5,9),false,(141533/250000)⟩⟩,
   .regular ⟨.polynomial 32,[31],⟨areaIndex (4,5,9),false,(648063/1000000)⟩⟩, .regular ⟨.polynomial 34,[35],⟨areaIndex (2,3,4),false,(30593/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[291, 310, 10, 17, 291],⟨areaIndex (0,2,7),false,(508333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[292, 311, 11, 18, 330, 37],⟨areaIndex (4,5,7),true,(14403/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[293, 312, 12, 19, 328, 31],⟨areaIndex (4,7,9),true,(55221/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[15, 17, 325, 330, 339, 11, 19],⟨areaIndex (1,2,8),true,(153547/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(153547/1000000)⟩, ⟨areaIndex (4,7,9),true,(55221/500000)⟩, ⟨areaIndex (4,5,7),true,(14403/62500)⟩,
   ⟨areaIndex (0,2,7),false,(508333/1000000)⟩, ⟨areaIndex (2,3,4),false,(30593/100000)⟩, ⟨areaIndex (4,5,9),false,(648063/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(141533/250000)⟩, ⟨areaIndex (2,4,9),false,(30593/100000)⟩, ⟨areaIndex (4,5,9),true,(108467/250000)⟩,
   ⟨areaIndex (2,5,7),true,(58529/200000)⟩, ⟨areaIndex (2,4,8),true,(293889/1000000)⟩, ⟨areaIndex (1,5,9),true,(382237/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[291, 30, 23, 323, 325, 316, 37],⟨areaIndex (2,8,9),true,(4149/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[290, 23, 311, 11, 5, 253],⟨areaIndex (3,4,8),false,(273703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[17, 20, 21, 316, 318, 308, 37],⟨areaIndex (3,7,9),true,(65211/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[9, 301, 2, 313, 10, 8],⟨areaIndex (4,8,9),false,(485401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[9, 303, 5, 6, 9],⟨areaIndex (4,5,7),false,(444621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[1, 302, 6, 23, 17, 5, 330],⟨areaIndex (1,2,7),true,(38527/250000)⟩⟩,
   .regular ⟨.polynomial 52,[332, 25],⟨areaIndex (0,2,4),true,(141299/200000)⟩⟩, .regular ⟨.polynomial 55,[25, 307],⟨areaIndex (2,4,5),true,(347047/500000)⟩⟩,
   .regular ⟨.polynomial 38,[2, 330, 322],⟨areaIndex (1,2,4),true,(85027/250000)⟩⟩, .regular ⟨.polynomial 39,[319, 8, 307],⟨areaIndex (2,5,9),true,(8799/25000)⟩⟩,
   .regular ⟨.polynomial 40,[34, 7, 309],⟨areaIndex (3,5,9),true,(389233/1000000)⟩⟩, .regular ⟨.polynomial 41,[315, 8, 308],⟨areaIndex (3,8,9),true,(158211/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(158211/500000)⟩, ⟨areaIndex (3,5,9),true,(389233/1000000)⟩, ⟨areaIndex (2,5,9),true,(8799/25000)⟩,
   ⟨areaIndex (1,2,4),true,(85027/250000)⟩, ⟨areaIndex (2,4,5),true,(347047/500000)⟩, ⟨areaIndex (0,2,4),true,(141299/200000)⟩,
   ⟨areaIndex (1,2,7),true,(38527/250000)⟩, ⟨areaIndex (4,5,7),false,(444621/1000000)⟩, ⟨areaIndex (4,8,9),false,(485401/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(65211/500000)⟩, ⟨areaIndex (3,4,8),false,(273703/1000000)⟩, ⟨areaIndex (2,8,9),true,(4149/25000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 53,[30, 13, 309],⟨areaIndex (4,8,9),true,(148843/500000)⟩⟩, .regular ⟨.polynomial 8,[331, 3, 329, 5, 266],⟨areaIndex (2,4,9),true,(117123/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[347, 328, 28, 6, 309],⟨areaIndex (4,5,7),true,(46091/200000)⟩⟩, .regular ⟨.polynomial 10,[29, 1, 345, 329, 310],⟨areaIndex (4,7,9),true,(27611/250000)⟩⟩,
   .regular ⟨.polynomial 11,[333, 314, 326, 5, 22],⟨areaIndex (3,5,8),true,(35589/200000)⟩⟩, .regular ⟨.polynomial 42,[351, 338, 348, 340, 15],⟨areaIndex (0,1,8),true,(126399/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[352, 40, 349, 1, 16],⟨areaIndex (0,5,8),true,(129853/1000000)⟩⟩, .regular ⟨.polynomial 13,[353, 6, 350, 7, 17],⟨areaIndex (0,8,9),true,(26083/125000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 346, 29, 351, 334, 1, 15],⟨areaIndex (0,2,8),true,(116777/500000)⟩⟩, .regular ⟨.polynomial 56,[10, 21, 11, 344, 337, 44, 274],⟨areaIndex (1,8,9),true,(46219/250000)⟩⟩,
   .regular ⟨.polynomial 44,[322, 340, 326, 14, 5, 336, 37],⟨areaIndex (3,5,7),true,(165929/1000000)⟩⟩, .regular ⟨.polynomial 45,[363, 45, 14, 4, 40, 333, 318],⟨areaIndex (1,5,8),true,(20919/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(20919/200000)⟩, ⟨areaIndex (3,5,7),true,(165929/1000000)⟩, ⟨areaIndex (1,8,9),true,(46219/250000)⟩,
   ⟨areaIndex (0,2,8),true,(116777/500000)⟩, ⟨areaIndex (0,8,9),true,(26083/125000)⟩, ⟨areaIndex (0,5,8),true,(129853/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(126399/1000000)⟩, ⟨areaIndex (3,5,8),true,(35589/200000)⟩, ⟨areaIndex (4,7,9),true,(27611/250000)⟩,
   ⟨areaIndex (4,5,7),true,(46091/200000)⟩, ⟨areaIndex (2,4,9),true,(117123/1000000)⟩, ⟨areaIndex (4,8,9),true,(148843/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 19,[17, 324, 338, 5, 38, 334, 27],⟨areaIndex (4,5,8),true,(204281/1000000)⟩⟩, .regular ⟨.polynomial 46,[18, 324, 339, 38, 39, 15, 30],⟨areaIndex (0,2,7),true,(31549/100000)⟩⟩,
   .regular ⟨.polynomial 58,[17, 325, 340, 37, 348, 16, 31],⟨areaIndex (1,2,7),true,(154167/1000000)⟩⟩, .regular ⟨.polynomial 54,[341, 325, 45, 17, 37, 326, 32],⟨areaIndex (2,7,8),true,(106703/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[346, 328, 336, 0, 20, 332, 281],⟨areaIndex (4,7,8),true,(23563/250000)⟩⟩, .regular ⟨.polynomial 48,[11, 360, 350],⟨areaIndex (0,1,4),true,(312399/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[325, 4, 344],⟨areaIndex (0,4,7),false,(473087/1000000)⟩⟩, .regular ⟨.polynomial 23,[326, 10, 362],⟨areaIndex (2,4,8),false,(555023/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[363, 358, 3],⟨areaIndex (0,4,7),true,(70063/250000)⟩⟩, .regular ⟨.polynomial 50,[14, 13, 331],⟨areaIndex (0,5,9),true,(431517/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 356, 348],⟨areaIndex (1,2,4),true,(340167/1000000)⟩⟩, .regular ⟨.polynomial 57,[11, 13, 333],⟨areaIndex (1,5,9),true,(382471/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(382471/1000000)⟩, ⟨areaIndex (1,2,4),true,(340167/1000000)⟩, ⟨areaIndex (0,5,9),true,(431517/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(70063/250000)⟩, ⟨areaIndex (2,4,8),false,(555023/1000000)⟩, ⟨areaIndex (0,4,7),false,(473087/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(312399/1000000)⟩, ⟨areaIndex (4,7,8),true,(23563/250000)⟩, ⟨areaIndex (2,7,8),true,(106703/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(154167/1000000)⟩, ⟨areaIndex (0,2,7),true,(31549/100000)⟩, ⟨areaIndex (4,5,8),true,(204281/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 27,[350, 8, 7],⟨areaIndex (2,4,8),true,(58791/200000)⟩⟩, .regular ⟨.polynomial 51,[347, 9, 337],⟨areaIndex (2,5,7),true,(292703/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[23, 22, 337],⟨areaIndex (4,5,9),true,(433899/1000000)⟩⟩, .regular ⟨.polynomial 32,[0],⟨areaIndex (2,5,9),false,(566101/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[30],⟨areaIndex (4,5,9),false,(16201/25000)⟩⟩, .regular ⟨.polynomial 34,[33],⟨areaIndex (2,3,4),false,(152953/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[337, 356, 9, 16, 337],⟨areaIndex (0,2,7),false,(20333/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[338, 357, 10, 17, 376, 35],⟨areaIndex (4,5,7),true,(115231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[339, 358, 11, 18, 374, 30],⟨areaIndex (4,7,9),true,(22089/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[14, 16, 371, 376, 385, 10, 18],⟨areaIndex (1,2,8),true,(38403/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[337, 29, 22, 369, 371, 362, 36],⟨areaIndex (2,8,9),true,(165967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[336, 22, 357, 10, 5, 299],⟨areaIndex (3,4,8),false,(136849/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(136849/500000)⟩, ⟨areaIndex (2,8,9),true,(165967/1000000)⟩, ⟨areaIndex (1,2,8),true,(38403/250000)⟩,
   ⟨areaIndex (4,7,9),true,(22089/200000)⟩, ⟨areaIndex (4,5,7),true,(115231/500000)⟩, ⟨areaIndex (0,2,7),false,(20333/40000)⟩,
   ⟨areaIndex (2,3,4),false,(152953/500000)⟩, ⟨areaIndex (4,5,9),false,(16201/25000)⟩, ⟨areaIndex (2,5,9),false,(566101/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(433899/1000000)⟩, ⟨areaIndex (2,5,7),true,(292703/1000000)⟩, ⟨areaIndex (2,4,8),true,(58791/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[16, 19, 20, 362, 364, 354, 36],⟨areaIndex (3,7,9),true,(32609/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[8, 348, 4, 5, 8],⟨areaIndex (4,5,7),false,(88919/200000)⟩⟩,
   .regular ⟨.polynomial 52,[376, 22],⟨areaIndex (0,2,4),true,(706553/1000000)⟩⟩, .regular ⟨.polynomial 55,[22, 351],⟨areaIndex (2,4,5),true,(347051/500000)⟩⟩,
   .regular ⟨.polynomial 39,[362, 5, 350],⟨areaIndex (2,5,9),true,(351967/1000000)⟩⟩, .regular ⟨.polynomial 40,[30, 4, 352],⟨areaIndex (3,5,9),true,(77873/200000)⟩⟩,
   .regular ⟨.polynomial 41,[358, 5, 351],⟨areaIndex (3,8,9),true,(79109/250000)⟩⟩, .regular ⟨.polynomial 53,[26, 10, 352],⟨areaIndex (4,8,9),true,(297697/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[374, 3, 372, 4, 309],⟨areaIndex (2,4,9),true,(937/8000)⟩⟩, .regular ⟨.polynomial 9,[390, 371, 24, 5, 352],⟨areaIndex (4,5,7),true,(3601/15625)⟩⟩,
   .regular ⟨.polynomial 11,[375, 356, 368, 4, 18],⟨areaIndex (3,5,8),true,(22247/125000)⟩⟩, .regular ⟨.polynomial 43,[393, 34, 390, 0, 11],⟨areaIndex (0,5,8),true,(129887/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(129887/1000000)⟩, ⟨areaIndex (3,5,8),true,(22247/125000)⟩, ⟨areaIndex (4,5,7),true,(3601/15625)⟩,
   ⟨areaIndex (2,4,9),true,(937/8000)⟩, ⟨areaIndex (4,8,9),true,(297697/1000000)⟩, ⟨areaIndex (3,8,9),true,(79109/250000)⟩,
   ⟨areaIndex (3,5,9),true,(77873/200000)⟩, ⟨areaIndex (2,5,9),true,(351967/1000000)⟩, ⟨areaIndex (2,4,5),true,(347051/500000)⟩,
   ⟨areaIndex (0,2,4),true,(706553/1000000)⟩, ⟨areaIndex (4,5,7),false,(88919/200000)⟩, ⟨areaIndex (3,7,9),true,(32609/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 13,[394, 4, 391, 5, 12],⟨areaIndex (0,8,9),true,(52169/250000)⟩⟩, .regular ⟨.polynomial 16,[9, 387, 23, 392, 375, 1, 11],⟨areaIndex (0,2,8),true,(58397/250000)⟩⟩,
   .regular ⟨.polynomial 56,[8, 16, 9, 385, 378, 38, 315],⟨areaIndex (1,8,9),true,(23117/125000)⟩⟩, .regular ⟨.polynomial 44,[363, 381, 367, 11, 4, 377, 31],⟨areaIndex (3,5,7),true,(10373/62500)⟩⟩,
   .regular ⟨.polynomial 45,[404, 39, 29, 4, 34, 374, 359],⟨areaIndex (1,5,8),true,(6539/62500)⟩⟩, .regular ⟨.polynomial 19,[14, 365, 379, 5, 32, 375, 22],⟨areaIndex (4,5,8),true,(204303/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[15, 365, 380, 32, 33, 13, 25],⟨areaIndex (0,2,7),true,(19721/62500)⟩⟩, .regular ⟨.polynomial 58,[32, 366, 381, 31, 389, 14, 26],⟨areaIndex (1,2,7),true,(19277/125000)⟩⟩,
   .regular ⟨.polynomial 54,[382, 366, 39, 15, 31, 367, 27],⟨areaIndex (2,7,8),true,(53361/500000)⟩⟩, .regular ⟨.polynomial 47,[387, 369, 377, 0, 17, 373, 322],⟨areaIndex (4,7,8),true,(18851/200000)⟩⟩,
   .regular ⟨.polynomial 23,[365, 8, 401],⟨areaIndex (2,4,8),false,(554989/1000000)⟩⟩, .regular ⟨.polynomial 49,[402, 397, 1],⟨areaIndex (0,4,7),true,(56051/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(56051/200000)⟩, ⟨areaIndex (2,4,8),false,(554989/1000000)⟩, ⟨areaIndex (4,7,8),true,(18851/200000)⟩,
   ⟨areaIndex (2,7,8),true,(53361/500000)⟩, ⟨areaIndex (1,2,7),true,(19277/125000)⟩, ⟨areaIndex (0,2,7),true,(19721/62500)⟩,
   ⟨areaIndex (4,5,8),true,(204303/1000000)⟩, ⟨areaIndex (1,5,8),true,(6539/62500)⟩, ⟨areaIndex (3,5,7),true,(10373/62500)⟩,
   ⟨areaIndex (1,8,9),true,(23117/125000)⟩, ⟨areaIndex (0,2,8),true,(58397/250000)⟩, ⟨areaIndex (0,8,9),true,(52169/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 50,[12, 11, 370],⟨areaIndex (0,5,9),true,(431563/1000000)⟩⟩, .regular ⟨.polynomial 25,[5, 395, 387],⟨areaIndex (1,2,4),true,(42527/125000)⟩⟩,
   .regular ⟨.polynomial 57,[9, 11, 372],⟨areaIndex (1,5,9),true,(2391/6250)⟩⟩, .regular ⟨.polynomial 27,[389, 6, 5],⟨areaIndex (2,4,8),true,(293977/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[18, 31, 375],⟨areaIndex (4,5,9),true,(433909/1000000)⟩⟩, .regular ⟨.polynomial 32,[0],⟨areaIndex (2,5,9),false,(566091/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[25],⟨areaIndex (4,5,9),false,(648033/1000000)⟩⟩, .regular ⟨.polynomial 34,[27],⟨areaIndex (2,3,4),false,(152949/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[375, 394, 8, 13, 375],⟨areaIndex (0,2,7),false,(254161/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[376, 395, 9, 14, 411, 24],⟨areaIndex (4,7,9),true,(55223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[373, 23, 17, 405, 407, 398, 29],⟨areaIndex (2,8,9),true,(165969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[372, 17, 393, 7, 3, 335],⟨areaIndex (3,4,8),false,(8553/31250)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(8553/31250)⟩, ⟨areaIndex (2,8,9),true,(165969/1000000)⟩, ⟨areaIndex (4,7,9),true,(55223/500000)⟩,
   ⟨areaIndex (0,2,7),false,(254161/500000)⟩, ⟨areaIndex (2,3,4),false,(152949/500000)⟩, ⟨areaIndex (4,5,9),false,(648033/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(566091/1000000)⟩, ⟨areaIndex (4,5,9),true,(433909/1000000)⟩, ⟨areaIndex (2,4,8),true,(293977/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(2391/6250)⟩, ⟨areaIndex (1,2,4),true,(42527/125000)⟩, ⟨areaIndex (0,5,9),true,(431563/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[13, 14, 15, 398, 400, 390, 29],⟨areaIndex (3,7,9),true,(130441/1000000)⟩⟩, .regular ⟨.polynomial 52,[411, 16],⟨areaIndex (0,2,4),true,(176643/250000)⟩⟩,
   .regular ⟨.polynomial 55,[16, 386],⟨areaIndex (2,4,5),true,(138821/200000)⟩⟩, .regular ⟨.polynomial 39,[397, 4, 385],⟨areaIndex (2,5,9),true,(351969/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[24, 3, 387],⟨areaIndex (3,5,9),true,(389409/1000000)⟩⟩, .regular ⟨.polynomial 41,[393, 4, 386],⟨areaIndex (3,8,9),true,(316441/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[20, 8, 387],⟨areaIndex (4,8,9),true,(297701/1000000)⟩⟩, .regular ⟨.polynomial 11,[408, 389, 401, 2, 13],⟨areaIndex (3,5,8),true,(177987/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[426, 26, 423, 0, 8],⟨areaIndex (0,5,8),true,(129899/1000000)⟩⟩, .regular ⟨.polynomial 13,[427, 2, 424, 3, 9],⟨areaIndex (0,8,9),true,(208681/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 394, 408, 1, 22, 404, 13],⟨areaIndex (4,5,8),true,(20431/100000)⟩⟩, .regular ⟨.polynomial 46,[9, 394, 409, 22, 23, 7, 16],⟨areaIndex (0,2,7),true,(315551/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(315551/1000000)⟩, ⟨areaIndex (4,5,8),true,(20431/100000)⟩, ⟨areaIndex (0,8,9),true,(208681/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(129899/1000000)⟩, ⟨areaIndex (3,5,8),true,(177987/1000000)⟩, ⟨areaIndex (4,8,9),true,(297701/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(316441/1000000)⟩, ⟨areaIndex (3,5,9),true,(389409/1000000)⟩, ⟨areaIndex (2,5,9),true,(351969/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(138821/200000)⟩, ⟨areaIndex (0,2,4),true,(176643/250000)⟩, ⟨areaIndex (3,7,9),true,(130441/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 58,[22, 395, 410, 21, 418, 8, 17],⟨areaIndex (1,2,7),true,(154237/1000000)⟩⟩, .regular ⟨.polynomial 59,[415, 396, 404, 9, 411, 8, 18],⟨areaIndex (2,3,7),true,(123391/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[137, 395, 429, 13, 432, 16, 14],⟨areaIndex (0,7,9),true,(2913/15625)⟩⟩, .regular ⟨.polynomial 61,[3, 434, 1],⟨areaIndex (0,2,3),true,(265971/500000)⟩⟩,
   .regular ⟨.polynomial 62,[435, 1, 15],⟨areaIndex (0,3,9),true,(409873/1000000)⟩⟩, .regular ⟨.polynomial 63,[8, 427, 401],⟨areaIndex (0,5,7),true,(315899/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[9, 8, 400],⟨areaIndex (0,5,9),true,(21579/50000)⟩⟩, .regular ⟨.polynomial 25,[6, 425, 417],⟨areaIndex (1,2,4),true,(340237/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(340237/1000000)⟩, ⟨areaIndex (0,5,9),true,(21579/50000)⟩, ⟨areaIndex (0,5,7),true,(315899/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(409873/1000000)⟩, ⟨areaIndex (0,2,3),true,(265971/500000)⟩, ⟨areaIndex (0,7,9),true,(2913/15625)⟩,
   ⟨areaIndex (2,3,7),true,(123391/1000000)⟩, ⟨areaIndex (1,2,7),true,(154237/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(265971/500000)⟩, ⟨areaIndex (0,2,7),true,(315551/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(409873/1000000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,5,7),true,(315899/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(129899/1000000)⟩, ⟨areaIndex (0,5,9),true,(21579/50000)⟩, ⟨areaIndex (0,7,9),true,(2913/15625)⟩,
   ⟨areaIndex (0,8,9),true,(208681/1000000)⟩, ⟨areaIndex (1,2,4),true,(340237/1000000)⟩, ⟨areaIndex (2,4,5),true,(138821/200000)⟩,
   ⟨areaIndex (4,5,8),true,(20431/100000)⟩]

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
  have hsub : exported.all (state32.contains) = true := by decide +kernel
  intro e he
  exact hb33 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmppmmpStage0
