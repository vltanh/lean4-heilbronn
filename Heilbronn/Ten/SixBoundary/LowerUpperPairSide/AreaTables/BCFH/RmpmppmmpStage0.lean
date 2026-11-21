module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmppmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmppmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(357611/500000)), ((21139/200000),(524399/1000000)), ((473041/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((473041/1000000),(881577/1000000)), ((91829/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((276889/1000000),(46361/62500)), ((212863/1000000),(164209/250000)), ((11223/100000),(745057/1000000)), ((45259/100000),(896563/1000000)), ((71/100),(1)), ((119863/1000000),(256677/500000))]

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
   Bracket.fact (1,4,8) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(384898244757/500000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(956007187/1000000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(194965140879/250000000000)⟩, ⟨areaIndex (0,1,2),false,(138731968951/250000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (384898244757/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (956007187/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (194965140879/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (138731968951/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,2,4,7,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 1 2 4 5 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 9 2 4 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 8 0 4 7 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 8 2 3 4 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,1,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,2,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (1,2,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,3,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (1,4,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (4,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,1,4) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,2,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,2,4) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,2,8) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,3,4) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,4,5) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨7,1,3,4,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 1 4 2 5 7 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,3,5,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,5,7,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def terms40 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (0,3,5) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 1 4 2 3 5 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hbox hs,
   clause23_holds S hbox hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   clause40_holds S hs,
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 43, 24],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 44, 14],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[55, 47, 53, 52, 11],⟨areaIndex (0,2,5),true,(93851/1000000)⟩⟩, .regular ⟨.polynomial 3,[56, 45, 55, 52, 11],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 44, 53, 48, 10],⟨areaIndex (0,2,7),true,(25703/250000)⟩⟩, .regular ⟨.polynomial 5,[58, 30, 2, 44, 13],⟨areaIndex (1,2,5),true,(102913/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[59, 29, 56, 42, 11],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 7,[1, 33, 43, 34, 7],⟨areaIndex (1,2,3),true,(3851/40000)⟩⟩,
   .regular ⟨.polynomial 8,[58, 39, 51, 47, 17],⟨areaIndex (2,4,8),true,(1813/15625)⟩⟩, .regular ⟨.polynomial 9,[3, 24, 43, 30, 11],⟨areaIndex (1,5,8),true,(212547/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[35, 25, 31, 28, 12],⟨areaIndex (4,5,8),true,(94653/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 27, 53, 37, 18],⟨areaIndex (2,4,9),true,(93141/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(93141/1000000)⟩, ⟨areaIndex (4,5,8),true,(94653/1000000)⟩, ⟨areaIndex (1,5,8),true,(212547/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(1813/15625)⟩, ⟨areaIndex (1,2,3),true,(3851/40000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩,
   ⟨areaIndex (1,2,5),true,(102913/1000000)⟩, ⟨areaIndex (0,2,7),true,(25703/250000)⟩, ⟨areaIndex (0,1,9),true,(25661/250000)⟩,
   ⟨areaIndex (0,2,5),true,(93851/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[1, 65, 33, 64, 3, 63, 13],⟨areaIndex (0,1,8),true,(110523/1000000)⟩⟩, .regular ⟨.polynomial 13,[27, 6, 33, 55, 4, 53, 11],⟨areaIndex (2,4,7),true,(60583/500000)⟩⟩,
   .regular ⟨.polynomial 14,[58, 33, 54, 5, 56, 34, 13],⟨areaIndex (4,7,9),true,(29121/200000)⟩⟩, .regular ⟨.polynomial 15,[43, 27, 33, 35, 42, 29, 16],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 59, 47],⟨areaIndex (0,1,4),true,(296523/1000000)⟩⟩, .regular ⟨.polynomial 17,[12, 58, 37],⟨areaIndex (0,2,8),true,(72203/250000)⟩⟩,
   .regular ⟨.polynomial 18,[56, 50, 4],⟨areaIndex (1,2,4),true,(153583/500000)⟩⟩, .regular ⟨.polynomial 19,[52, 49, 3],⟨areaIndex (1,3,8),true,(56303/200000)⟩⟩,
   .regular ⟨.polynomial 20,[52, 49, 5],⟨areaIndex (1,4,9),true,(66321/200000)⟩⟩, .regular ⟨.polynomial 21,[10, 35, 33],⟨areaIndex (4,5,7),true,(280653/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[57],⟨areaIndex (0,1,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 23,[48],⟨areaIndex (2,4,9),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (0,1,4),false,(721/1000)⟩, ⟨areaIndex (4,5,7),true,(280653/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(66321/200000)⟩, ⟨areaIndex (1,3,8),true,(56303/200000)⟩, ⟨areaIndex (1,2,4),true,(153583/500000)⟩,
   ⟨areaIndex (0,2,8),true,(72203/250000)⟩, ⟨areaIndex (0,1,4),true,(296523/1000000)⟩, ⟨areaIndex (3,7,8),true,(19103/200000)⟩,
   ⟨areaIndex (4,7,9),true,(29121/200000)⟩, ⟨areaIndex (2,4,7),true,(60583/500000)⟩, ⟨areaIndex (0,1,8),true,(110523/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[42],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 24,[52],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 25,[51],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[4, 58, 70, 14, 80, 35],⟨areaIndex (0,2,8),false,(642157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 59, 71, 15, 24, 34],⟨areaIndex (0,8,9),false,(159961/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[6, 60, 72, 16, 79, 10],⟨areaIndex (2,4,8),true,(129137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[7, 61, 73, 17, 72, 9],⟨areaIndex (4,8,9),true,(13229/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[39, 1, 74, 13, 77, 57, 47],⟨areaIndex (3,8,9),true,(60123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[4, 52, 73, 27, 82, 2],⟨areaIndex (2,4,7),true,(121183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[5, 53, 74, 28, 81, 61, 50],⟨areaIndex (3,4,7),true,(123619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[6, 54, 75, 29, 80, 60, 2],⟨areaIndex (3,7,9),true,(124299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[7, 55, 76, 30, 77, 23, 4],⟨areaIndex (4,7,9),true,(186427/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(186427/1000000)⟩, ⟨areaIndex (3,7,9),true,(124299/1000000)⟩, ⟨areaIndex (3,4,7),true,(123619/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(121183/1000000)⟩, ⟨areaIndex (3,8,9),true,(60123/500000)⟩, ⟨areaIndex (4,8,9),true,(13229/100000)⟩,
   ⟨areaIndex (2,4,8),true,(129137/1000000)⟩, ⟨areaIndex (0,8,9),false,(159961/250000)⟩, ⟨areaIndex (0,2,8),false,(642157/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,0,2, false⟩,[42, 0, 76, 80, 86, 29],⟨areaIndex (0,2,7),true,(51617/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[8, 48, 77, 78, 90, 74, 73],⟨areaIndex (1,2,7),true,(60017/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[42, 53, 28, 18, 30, 65],⟨areaIndex (2,3,8),true,(206353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[43, 54, 29, 19, 33, 14],⟨areaIndex (2,5,8),false,(554277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[15, 55, 61, 1, 34, 74],⟨areaIndex (1,5,8),true,(224031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[16, 56, 62, 2, 16],⟨areaIndex (2,3,8),false,(107/200)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[17, 57, 63, 3, 67, 60],⟨areaIndex (4,5,8),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[44, 21, 65, 10, 16, 17],⟨areaIndex (3,4,7),false,(6843/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[45, 1, 65, 14, 97, 27, 95],⟨areaIndex (0,1,8),true,(15741/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[46, 2, 66, 15, 18, 19],⟨areaIndex (3,4,8),false,(104579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 58, 66, 68, 71, 16],⟨areaIndex (2,4,7),true,(13811/100000)⟩⟩, .regular ⟨.polynomial 26,[67, 31],⟨areaIndex (2,3,5),true,(139073/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(139073/200000)⟩, ⟨areaIndex (2,4,7),true,(13811/100000)⟩, ⟨areaIndex (3,4,8),false,(104579/500000)⟩,
   ⟨areaIndex (0,1,8),true,(15741/100000)⟩, ⟨areaIndex (3,4,7),false,(6843/25000)⟩, ⟨areaIndex (4,5,8),true,(99767/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (1,5,8),true,(224031/1000000)⟩, ⟨areaIndex (2,5,8),false,(554277/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(206353/1000000)⟩, ⟨areaIndex (1,2,7),true,(60017/500000)⟩, ⟨areaIndex (0,2,7),true,(51617/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[3, 91, 79],⟨areaIndex (0,1,4),true,(34341/100000)⟩⟩, .regular ⟨.polynomial 28,[12, 90, 69],⟨areaIndex (0,2,8),true,(144617/500000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 82, 3],⟨areaIndex (1,2,4),true,(43893/125000)⟩⟩, .regular ⟨.polynomial 30,[13, 81, 71],⟨areaIndex (1,2,8),true,(153017/500000)⟩⟩,
   .regular ⟨.polynomial 31,[85, 84, 18],⟨areaIndex (1,3,4),true,(309619/1000000)⟩⟩, .regular ⟨.polynomial 32,[84, 12, 10],⟨areaIndex (1,4,5),true,(208399/500000)⟩⟩,
   .regular ⟨.polynomial 2,[107, 99, 105, 104, 31],⟨areaIndex (0,2,5),true,(101513/1000000)⟩⟩, .regular ⟨.polynomial 3,[108, 97, 6, 48, 63],⟨areaIndex (0,1,9),true,(54979/500000)⟩⟩,
   .regular ⟨.polynomial 5,[109, 81, 1, 5, 64],⟨areaIndex (1,2,5),true,(22729/200000)⟩⟩, .regular ⟨.polynomial 6,[110, 45, 107, 93, 62],⟨areaIndex (0,2,9),true,(94349/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 84, 94, 86, 34],⟨areaIndex (1,2,3),true,(142711/1000000)⟩⟩, .regular ⟨.polynomial 9,[2, 74, 93, 80, 34],⟨areaIndex (1,5,8),true,(56283/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(56283/250000)⟩, ⟨areaIndex (1,2,3),true,(142711/1000000)⟩, ⟨areaIndex (0,2,9),true,(94349/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(22729/200000)⟩, ⟨areaIndex (0,1,9),true,(54979/500000)⟩, ⟨areaIndex (0,2,5),true,(101513/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(208399/500000)⟩, ⟨areaIndex (1,3,4),true,(309619/1000000)⟩, ⟨areaIndex (1,2,8),true,(153017/500000)⟩,
   ⟨areaIndex (1,2,4),true,(43893/125000)⟩, ⟨areaIndex (0,2,8),true,(144617/500000)⟩, ⟨areaIndex (0,1,4),true,(34341/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[93, 24, 92, 25, 16],⟨areaIndex (1,7,9),true,(105573/1000000)⟩⟩, .regular ⟨.polynomial 35,[108, 92, 104, 41, 15],⟨areaIndex (0,1,8),true,(41631/250000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 77, 109, 83, 20],⟨areaIndex (0,5,8),true,(98777/1000000)⟩⟩, .regular ⟨.polynomial 11,[5, 79, 105, 89, 70],⟨areaIndex (2,4,9),true,(93143/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[86, 95, 84, 10, 85, 96, 69],⟨areaIndex (5,7,8),true,(23637/250000)⟩⟩, .regular ⟨.polynomial 15,[93, 0, 83, 85, 17, 79, 66],⟨areaIndex (3,7,8),true,(95867/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 109, 97],⟨areaIndex (0,1,4),true,(88131/250000)⟩⟩, .regular ⟨.polynomial 38,[114, 4, 82],⟨areaIndex (0,3,5),true,(284777/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[101, 98, 2],⟨areaIndex (1,3,8),true,(281867/1000000)⟩⟩, .regular ⟨.polynomial 20,[101, 8, 33],⟨areaIndex (1,4,9),true,(77/200)⟩⟩,
   .regular ⟨.polynomial 39,[92, 90, 5],⟨areaIndex (2,5,8),true,(70137/250000)⟩⟩, .regular ⟨.polynomial 22,[18],⟨areaIndex (0,1,4),false,(690381/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(690381/1000000)⟩, ⟨areaIndex (2,5,8),true,(70137/250000)⟩, ⟨areaIndex (1,4,9),true,(77/200)⟩,
   ⟨areaIndex (1,3,8),true,(281867/1000000)⟩, ⟨areaIndex (0,3,5),true,(284777/1000000)⟩, ⟨areaIndex (0,1,4),true,(88131/250000)⟩,
   ⟨areaIndex (3,7,8),true,(95867/1000000)⟩, ⟨areaIndex (5,7,8),true,(23637/250000)⟩, ⟨areaIndex (2,4,9),true,(93143/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(98777/1000000)⟩, ⟨areaIndex (0,1,8),true,(41631/250000)⟩, ⟨areaIndex (1,7,9),true,(105573/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 40,[13],⟨areaIndex (1,2,5),true,(142711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[1, 104, 116, 11, 126, 81],⟨areaIndex (0,2,8),false,(315769/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[2, 105, 117, 12, 18, 80],⟨areaIndex (0,8,9),false,(314101/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[3, 106, 118, 13, 85, 80],⟨areaIndex (1,2,8),false,(401/625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[4, 107, 119, 14, 126, 25],⟨areaIndex (2,4,8),true,(140789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[5, 108, 120, 15, 119, 7],⟨areaIndex (4,8,9),true,(2907/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[4, 98, 119, 41, 120, 14, 0],⟨areaIndex (4,7,9),true,(95079/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,2, false⟩,[85, 0, 119, 123, 129, 21],⟨areaIndex (0,2,7),true,(2581/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[5, 91, 120, 121, 133, 28, 116],⟨areaIndex (1,2,7),true,(124537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[5, 101, 111, 0, 28, 109, 98],⟨areaIndex (3,4,7),true,(32021/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[86, 97, 22, 13, 23, 34],⟨areaIndex (2,3,8),true,(4227/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[87, 98, 23, 14, 10, 58],⟨areaIndex (2,5,8),false,(550217/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(550217/1000000)⟩, ⟨areaIndex (2,3,8),true,(4227/20000)⟩, ⟨areaIndex (3,4,7),true,(32021/250000)⟩,
   ⟨areaIndex (1,2,7),true,(124537/1000000)⟩, ⟨areaIndex (0,2,7),true,(2581/25000)⟩, ⟨areaIndex (4,7,9),true,(95079/500000)⟩,
   ⟨areaIndex (4,8,9),true,(2907/20000)⟩, ⟨areaIndex (2,4,8),true,(140789/1000000)⟩, ⟨areaIndex (1,2,8),false,(401/625)⟩,
   ⟨areaIndex (0,8,9),false,(314101/500000)⟩, ⟨areaIndex (0,2,8),false,(315769/500000)⟩, ⟨areaIndex (1,2,5),true,(142711/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[59, 99, 13, 1, 11, 118],⟨areaIndex (1,5,8),true,(229297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[60, 100, 14, 2, 60],⟨areaIndex (2,3,8),false,(133363/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[61, 101, 15, 3, 111, 104],⟨areaIndex (4,5,8),true,(49963/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[88, 0, 16, 10, 140, 20, 138],⟨areaIndex (0,1,8),true,(175589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[4, 23, 108, 110, 113, 11],⟨areaIndex (2,4,7),true,(141099/1000000)⟩⟩, .regular ⟨.polynomial 41,[119, 24],⟨areaIndex (1,3,5),true,(347199/500000)⟩⟩,
   .regular ⟨.polynomial 26,[110, 24],⟨areaIndex (2,3,5),true,(695717/1000000)⟩⟩, .regular ⟨.polynomial 27,[3, 134, 122],⟨areaIndex (0,1,4),true,(361589/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 133, 112],⟨areaIndex (0,2,8),true,(7231/25000)⟩⟩, .regular ⟨.polynomial 29,[12, 125, 4],⟨areaIndex (1,2,4),true,(89659/250000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 124, 114],⟨areaIndex (1,2,8),true,(310537/1000000)⟩⟩, .regular ⟨.polynomial 31,[128, 127, 13],⟨areaIndex (1,3,4),true,(78521/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(78521/250000)⟩, ⟨areaIndex (1,2,8),true,(310537/1000000)⟩, ⟨areaIndex (1,2,4),true,(89659/250000)⟩,
   ⟨areaIndex (0,2,8),true,(7231/25000)⟩, ⟨areaIndex (0,1,4),true,(361589/1000000)⟩, ⟨areaIndex (2,3,5),true,(695717/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(347199/500000)⟩, ⟨areaIndex (2,4,7),true,(141099/1000000)⟩, ⟨areaIndex (0,1,8),true,(175589/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(49963/500000)⟩, ⟨areaIndex (2,3,8),false,(133363/250000)⟩, ⟨areaIndex (1,5,8),true,(229297/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 32,[127, 11, 9],⟨areaIndex (1,4,5),true,(422223/1000000)⟩⟩, .regular ⟨.polynomial 3,[150, 139, 5, 39, 105],⟨areaIndex (0,1,9),true,(11191/100000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 124, 134, 126, 74],⟨areaIndex (1,2,3),true,(36247/250000)⟩⟩, .regular ⟨.polynomial 42,[150, 8, 31, 26, 103],⟨areaIndex (0,2,5),true,(26597/250000)⟩⟩,
   .regular ⟨.polynomial 9,[27, 115, 10, 29, 75],⟨areaIndex (1,5,8),true,(11471/50000)⟩⟩, .regular ⟨.polynomial 36,[8, 116, 148, 30, 15],⟨areaIndex (0,5,8),true,(49667/500000)⟩⟩,
   .regular ⟨.polynomial 37,[124, 133, 122, 5, 31, 134, 107],⟨areaIndex (5,7,8),true,(95383/1000000)⟩⟩, .regular ⟨.polynomial 15,[131, 0, 121, 123, 12, 117, 104],⟨areaIndex (3,7,8),true,(6001/62500)⟩⟩,
   .regular ⟨.polynomial 38,[151, 2, 119],⟨areaIndex (0,3,5),true,(142667/500000)⟩⟩, .regular ⟨.polynomial 19,[138, 135, 1],⟨areaIndex (1,3,8),true,(8813/31250)⟩⟩,
   .regular ⟨.polynomial 39,[128, 126, 3],⟨areaIndex (2,5,8),true,(281383/1000000)⟩⟩, .regular ⟨.polynomial 22,[11],⟨areaIndex (0,1,4),false,(171479/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(171479/250000)⟩, ⟨areaIndex (2,5,8),true,(281383/1000000)⟩, ⟨areaIndex (1,3,8),true,(8813/31250)⟩,
   ⟨areaIndex (0,3,5),true,(142667/500000)⟩, ⟨areaIndex (3,7,8),true,(6001/62500)⟩, ⟨areaIndex (5,7,8),true,(95383/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(49667/500000)⟩, ⟨areaIndex (1,5,8),true,(11471/50000)⟩, ⟨areaIndex (0,2,5),true,(26597/250000)⟩,
   ⟨areaIndex (1,2,3),true,(36247/250000)⟩, ⟨areaIndex (0,1,9),true,(11191/100000)⟩, ⟨areaIndex (1,4,5),true,(422223/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 40,[9],⟨areaIndex (1,2,5),true,(36247/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[1, 140, 152, 21, 11, 115],⟨areaIndex (0,8,9),false,(626297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[2, 141, 153, 22, 120, 115],⟨areaIndex (1,2,8),false,(320363/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[3, 142, 154, 23, 161, 17],⟨areaIndex (2,4,8),true,(142721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[2, 123, 152, 153, 165, 17, 148],⟨areaIndex (1,2,7),true,(62651/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[2, 133, 143, 0, 17, 141, 130],⟨areaIndex (3,4,7),true,(128779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[118, 129, 13, 8, 15, 23],⟨areaIndex (2,3,8),true,(26471/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[119, 130, 14, 9, 6, 90],⟨areaIndex (2,5,8),false,(549867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[91, 131, 9, 1, 16, 11],⟨areaIndex (0,5,8),true,(99429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[92, 132, 10, 2, 8, 27],⟨areaIndex (1,5,8),true,(57573/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[93, 133, 11, 3, 93],⟨areaIndex (2,3,8),false,(532617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[94, 134, 12, 4, 144, 137],⟨areaIndex (4,5,8),true,(100011/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(100011/1000000)⟩, ⟨areaIndex (2,3,8),false,(532617/1000000)⟩, ⟨areaIndex (1,5,8),true,(57573/250000)⟩,
   ⟨areaIndex (0,5,8),true,(99429/1000000)⟩, ⟨areaIndex (2,5,8),false,(549867/1000000)⟩, ⟨areaIndex (2,3,8),true,(26471/125000)⟩,
   ⟨areaIndex (3,4,7),true,(128779/1000000)⟩, ⟨areaIndex (1,2,7),true,(62651/500000)⟩, ⟨areaIndex (2,4,8),true,(142721/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(320363/500000)⟩, ⟨areaIndex (0,8,9),false,(626297/1000000)⟩, ⟨areaIndex (1,2,5),true,(36247/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[121, 0, 13, 8, 173, 28, 171],⟨areaIndex (0,1,8),true,(22341/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 18, 141, 143, 146, 9],⟨areaIndex (2,4,7),true,(35379/250000)⟩⟩,
   .regular ⟨.polynomial 41,[152, 19],⟨areaIndex (1,3,5),true,(695233/1000000)⟩⟩, .regular ⟨.polynomial 26,[143, 19],⟨areaIndex (2,3,5),true,(347933/500000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 167, 155],⟨areaIndex (0,1,4),true,(45591/125000)⟩⟩, .regular ⟨.polynomial 43,[172, 8, 140],⟨areaIndex (0,3,5),true,(285429/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[13, 158, 4],⟨areaIndex (1,2,4),true,(179909/500000)⟩⟩, .regular ⟨.polynomial 30,[14, 157, 147],⟨areaIndex (1,2,8),true,(155651/500000)⟩⟩,
   .regular ⟨.polynomial 31,[161, 160, 14],⟨areaIndex (1,3,4),true,(314779/1000000)⟩⟩, .regular ⟨.polynomial 32,[160, 11, 9],⟨areaIndex (1,4,5),true,(423303/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[183, 172, 5, 72, 138],⟨areaIndex (0,1,9),true,(56123/500000)⟩⟩, .regular ⟨.polynomial 33,[4, 157, 167, 159, 107],⟨areaIndex (1,2,3),true,(145347/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(145347/1000000)⟩, ⟨areaIndex (0,1,9),true,(56123/500000)⟩, ⟨areaIndex (1,4,5),true,(423303/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(314779/1000000)⟩, ⟨areaIndex (1,2,8),true,(155651/500000)⟩, ⟨areaIndex (1,2,4),true,(179909/500000)⟩,
   ⟨areaIndex (0,3,5),true,(285429/1000000)⟩, ⟨areaIndex (0,1,4),true,(45591/125000)⟩, ⟨areaIndex (2,3,5),true,(347933/500000)⟩,
   ⟨areaIndex (1,3,5),true,(695233/1000000)⟩, ⟨areaIndex (2,4,7),true,(35379/250000)⟩, ⟨areaIndex (0,1,8),true,(22341/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 42,[183, 8, 6, 23, 136],⟨areaIndex (0,2,5),true,(6697/62500)⟩⟩, .regular ⟨.polynomial 9,[24, 148, 10, 26, 108],⟨areaIndex (1,5,8),true,(230551/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[41, 149, 181, 27, 15],⟨areaIndex (0,5,8),true,(24909/250000)⟩⟩, .regular ⟨.polynomial 37,[157, 166, 155, 5, 28, 167, 140],⟨areaIndex (5,7,8),true,(95613/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[164, 0, 154, 156, 12, 150, 137],⟨areaIndex (3,7,8),true,(96063/1000000)⟩⟩, .regular ⟨.polynomial 38,[184, 2, 152],⟨areaIndex (0,3,5),true,(71409/250000)⟩⟩,
   .regular ⟨.polynomial 19,[171, 168, 1],⟨areaIndex (1,3,8),true,(282063/1000000)⟩⟩, .regular ⟨.polynomial 39,[161, 159, 3],⟨areaIndex (2,5,8),true,(281613/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[11],⟨areaIndex (0,1,4),false,(685221/1000000)⟩⟩, .regular ⟨.polynomial 40,[9],⟨areaIndex (1,2,5),true,(145347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[1, 173, 185, 21, 11, 148],⟨areaIndex (0,8,9),false,(312997/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[2, 174, 186, 22, 153, 148],⟨areaIndex (1,2,8),false,(640589/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(640589/1000000)⟩, ⟨areaIndex (0,8,9),false,(312997/500000)⟩, ⟨areaIndex (1,2,5),true,(145347/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(685221/1000000)⟩, ⟨areaIndex (2,5,8),true,(281613/1000000)⟩, ⟨areaIndex (1,3,8),true,(282063/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(71409/250000)⟩, ⟨areaIndex (3,7,8),true,(96063/1000000)⟩, ⟨areaIndex (5,7,8),true,(95613/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(24909/250000)⟩, ⟨areaIndex (1,5,8),true,(230551/1000000)⟩, ⟨areaIndex (0,2,5),true,(6697/62500)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[3, 175, 187, 23, 194, 17],⟨areaIndex (2,4,8),true,(71513/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[2, 156, 185, 186, 198, 17, 181],⟨areaIndex (1,2,7),true,(125431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[2, 166, 176, 0, 17, 174, 163],⟨areaIndex (3,4,7),true,(16111/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[151, 162, 13, 8, 15, 23],⟨areaIndex (2,3,8),true,(105939/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[152, 163, 14, 9, 6, 123],⟨areaIndex (2,5,8),false,(54979/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[124, 164, 9, 1, 16, 11],⟨areaIndex (0,5,8),true,(99673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[125, 165, 10, 2, 8, 27],⟨areaIndex (1,5,8),true,(46153/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[126, 166, 11, 3, 126],⟨areaIndex (2,3,8),false,(532387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[127, 167, 12, 4, 177, 170],⟨areaIndex (4,5,8),true,(20007/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[154, 0, 13, 8, 206, 28, 204],⟨areaIndex (0,1,8),true,(179801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 18, 174, 176, 179, 9],⟨areaIndex (2,4,7),true,(141587/1000000)⟩⟩, .regular ⟨.polynomial 41,[185, 19],⟨areaIndex (1,3,5),true,(695463/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(695463/1000000)⟩, ⟨areaIndex (2,4,7),true,(141587/1000000)⟩, ⟨areaIndex (0,1,8),true,(179801/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(20007/200000)⟩, ⟨areaIndex (2,3,8),false,(532387/1000000)⟩, ⟨areaIndex (1,5,8),true,(46153/200000)⟩,
   ⟨areaIndex (0,5,8),true,(99673/1000000)⟩, ⟨areaIndex (2,5,8),false,(54979/100000)⟩, ⟨areaIndex (2,3,8),true,(105939/500000)⟩,
   ⟨areaIndex (3,4,7),true,(16111/125000)⟩, ⟨areaIndex (1,2,7),true,(125431/1000000)⟩, ⟨areaIndex (2,4,8),true,(71513/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 26,[176, 19],⟨areaIndex (2,3,5),true,(695913/1000000)⟩⟩, .regular ⟨.polynomial 27,[3, 200, 188],⟨areaIndex (0,1,4),true,(365801/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[205, 8, 173],⟨areaIndex (0,3,5),true,(285673/1000000)⟩⟩, .regular ⟨.polynomial 29,[13, 191, 4],⟨areaIndex (1,2,4),true,(180009/500000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 190, 180],⟨areaIndex (1,2,8),true,(311431/1000000)⟩⟩, .regular ⟨.polynomial 31,[194, 193, 14],⟨areaIndex (1,3,4),true,(39361/125000)⟩⟩,
   .regular ⟨.polynomial 32,[193, 11, 9],⟨areaIndex (1,4,5),true,(2119/5000)⟩⟩, .regular ⟨.polynomial 3,[216, 205, 5, 105, 171],⟨areaIndex (0,1,9),true,(112361/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 190, 200, 192, 140],⟨areaIndex (1,2,3),true,(2272/15625)⟩⟩, .regular ⟨.polynomial 42,[216, 8, 6, 23, 169],⟨areaIndex (0,2,5),true,(3353/31250)⟩⟩,
   .regular ⟨.polynomial 9,[24, 181, 10, 26, 141],⟨areaIndex (1,5,8),true,(57709/250000)⟩⟩, .regular ⟨.polynomial 36,[74, 182, 214, 27, 15],⟨areaIndex (0,5,8),true,(99719/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(99719/1000000)⟩, ⟨areaIndex (1,5,8),true,(57709/250000)⟩, ⟨areaIndex (0,2,5),true,(3353/31250)⟩,
   ⟨areaIndex (1,2,3),true,(2272/15625)⟩, ⟨areaIndex (0,1,9),true,(112361/1000000)⟩, ⟨areaIndex (1,4,5),true,(2119/5000)⟩,
   ⟨areaIndex (1,3,4),true,(39361/125000)⟩, ⟨areaIndex (1,2,8),true,(311431/1000000)⟩, ⟨areaIndex (1,2,4),true,(180009/500000)⟩,
   ⟨areaIndex (0,3,5),true,(285673/1000000)⟩, ⟨areaIndex (0,1,4),true,(365801/1000000)⟩, ⟨areaIndex (2,3,5),true,(695913/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 44,[11, 199, 183, 8, 28, 6, 171],⟨areaIndex (2,3,8),true,(211981/1000000)⟩⟩, .regular ⟨.polynomial 37,[191, 200, 189, 6, 29, 201, 174],⟨areaIndex (5,7,8),true,(957/10000)⟩⟩,
   .regular ⟨.polynomial 15,[198, 0, 188, 190, 13, 184, 171],⟨areaIndex (3,7,8),true,(1201/12500)⟩⟩, .regular ⟨.polynomial 38,[218, 3, 186],⟨areaIndex (0,3,5),true,(285719/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[205, 202, 1],⟨areaIndex (1,3,8),true,(1763/6250)⟩⟩, .regular ⟨.polynomial 39,[195, 193, 3],⟨areaIndex (2,5,8),true,(2817/10000)⟩⟩,
   .regular ⟨.polynomial 22,[12],⟨areaIndex (0,1,4),false,(85639/125000)⟩⟩, .regular ⟨.polynomial 40,[10],⟨areaIndex (1,2,5),true,(2272/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[1, 207, 219, 22, 12, 182],⟨areaIndex (0,8,9),false,(312969/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[2, 208, 220, 23, 187, 182],⟨areaIndex (1,2,8),false,(80071/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[3, 209, 221, 24, 228, 18],⟨areaIndex (2,4,8),true,(35769/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[2, 190, 219, 220, 232, 18, 215],⟨areaIndex (1,2,7),true,(125453/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(125453/1000000)⟩, ⟨areaIndex (2,4,8),true,(35769/250000)⟩, ⟨areaIndex (1,2,8),false,(80071/125000)⟩,
   ⟨areaIndex (0,8,9),false,(312969/500000)⟩, ⟨areaIndex (1,2,5),true,(2272/15625)⟩, ⟨areaIndex (0,1,4),false,(85639/125000)⟩,
   ⟨areaIndex (2,5,8),true,(2817/10000)⟩, ⟨areaIndex (1,3,8),true,(1763/6250)⟩, ⟨areaIndex (0,3,5),true,(285719/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(1201/12500)⟩, ⟨areaIndex (5,7,8),true,(957/10000)⟩, ⟨areaIndex (2,3,8),true,(211981/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[2, 200, 210, 0, 18, 208, 197],⟨areaIndex (3,4,7),true,(25781/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[185, 196, 14, 8, 5, 156],⟨areaIndex (2,5,8),false,(549769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[157, 197, 8, 13, 16, 10],⟨areaIndex (0,5,8),true,(99741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[158, 198, 9, 14, 7, 27],⟨areaIndex (1,5,8),true,(230909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[159, 199, 10, 15, 209, 202],⟨areaIndex (4,5,8),true,(25011/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[186, 0, 11, 6, 238, 27, 236],⟨areaIndex (0,1,8),true,(180171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[4, 16, 206, 208, 211, 7],⟨areaIndex (2,4,7),true,(141601/1000000)⟩⟩, .regular ⟨.polynomial 41,[217, 17],⟨areaIndex (1,3,5),true,(13911/20000)⟩⟩,
   .regular ⟨.polynomial 26,[208, 17],⟨areaIndex (2,3,5),true,(69593/100000)⟩⟩, .regular ⟨.polynomial 27,[3, 232, 220],⟨areaIndex (0,1,4),true,(366171/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[237, 7, 205],⟨areaIndex (0,3,5),true,(285741/1000000)⟩⟩, .regular ⟨.polynomial 29,[11, 223, 4],⟨areaIndex (1,2,4),true,(180027/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(180027/500000)⟩, ⟨areaIndex (0,3,5),true,(285741/1000000)⟩, ⟨areaIndex (0,1,4),true,(366171/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(69593/100000)⟩, ⟨areaIndex (1,3,5),true,(13911/20000)⟩, ⟨areaIndex (2,4,7),true,(141601/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(180171/1000000)⟩, ⟨areaIndex (4,5,8),true,(25011/250000)⟩, ⟨areaIndex (1,5,8),true,(230909/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(99741/1000000)⟩, ⟨areaIndex (2,5,8),false,(549769/1000000)⟩, ⟨areaIndex (3,4,7),true,(25781/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 30,[12, 222, 212],⟨areaIndex (1,2,8),true,(311453/1000000)⟩⟩, .regular ⟨.polynomial 31,[226, 225, 12],⟨areaIndex (1,3,4),true,(62981/200000)⟩⟩,
   .regular ⟨.polynomial 32,[225, 10, 9],⟨areaIndex (1,4,5),true,(423953/1000000)⟩⟩, .regular ⟨.polynomial 3,[248, 237, 5, 137, 203],⟨areaIndex (0,1,9),true,(281/2500)⟩⟩,
   .regular ⟨.polynomial 33,[4, 222, 232, 224, 172],⟨areaIndex (1,2,3),true,(145419/1000000)⟩⟩, .regular ⟨.polynomial 42,[248, 8, 6, 21, 201],⟨areaIndex (0,2,5),true,(4293/40000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 213, 7, 24, 173],⟨areaIndex (0,5,8),true,(99751/1000000)⟩⟩, .regular ⟨.polynomial 9,[23, 214, 11, 25, 174],⟨areaIndex (1,5,8),true,(28867/125000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 231, 215, 8, 26, 6, 203],⟨areaIndex (2,3,8),true,(212023/1000000)⟩⟩, .regular ⟨.polynomial 37,[223, 232, 221, 6, 27, 233, 206],⟨areaIndex (5,7,8),true,(95729/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[230, 0, 220, 222, 13, 216, 203],⟨areaIndex (3,7,8),true,(19217/200000)⟩⟩, .regular ⟨.polynomial 38,[250, 4, 218],⟨areaIndex (0,3,5),true,(285751/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(285751/1000000)⟩, ⟨areaIndex (3,7,8),true,(19217/200000)⟩, ⟨areaIndex (5,7,8),true,(95729/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(212023/1000000)⟩, ⟨areaIndex (1,5,8),true,(28867/125000)⟩, ⟨areaIndex (0,5,8),true,(99751/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(4293/40000)⟩, ⟨areaIndex (1,2,3),true,(145419/1000000)⟩, ⟨areaIndex (0,1,9),true,(281/2500)⟩,
   ⟨areaIndex (1,4,5),true,(423953/1000000)⟩, ⟨areaIndex (1,3,4),true,(62981/200000)⟩, ⟨areaIndex (1,2,8),true,(311453/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 19,[237, 234, 1],⟨areaIndex (1,3,8),true,(56417/200000)⟩⟩, .regular ⟨.polynomial 39,[227, 225, 3],⟨areaIndex (2,5,8),true,(281729/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[12],⟨areaIndex (0,1,4),false,(137019/200000)⟩⟩, .regular ⟨.polynomial 40,[10],⟨areaIndex (1,2,5),true,(145419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[1, 239, 251, 22, 12, 214],⟨areaIndex (0,8,9),false,(625927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[2, 240, 252, 23, 219, 214],⟨areaIndex (1,2,8),false,(160141/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[3, 241, 253, 24, 260, 18],⟨areaIndex (2,4,8),true,(28617/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[2, 222, 251, 252, 264, 18, 247],⟨areaIndex (1,2,7),true,(125457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[2, 232, 242, 0, 18, 240, 229],⟨areaIndex (3,4,7),true,(32227/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[217, 228, 13, 8, 5, 188],⟨areaIndex (2,5,8),false,(549763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[189, 229, 8, 13, 16, 10],⟨areaIndex (0,5,8),true,(99763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[190, 230, 9, 14, 7, 27],⟨areaIndex (1,5,8),true,(230959/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(230959/1000000)⟩, ⟨areaIndex (0,5,8),true,(99763/1000000)⟩, ⟨areaIndex (2,5,8),false,(549763/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(32227/250000)⟩, ⟨areaIndex (1,2,7),true,(125457/1000000)⟩, ⟨areaIndex (2,4,8),true,(28617/200000)⟩,
   ⟨areaIndex (1,2,8),false,(160141/250000)⟩, ⟨areaIndex (0,8,9),false,(625927/1000000)⟩, ⟨areaIndex (1,2,5),true,(145419/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(137019/200000)⟩, ⟨areaIndex (2,5,8),true,(281729/1000000)⟩, ⟨areaIndex (1,3,8),true,(56417/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[191, 231, 10, 15, 241, 234],⟨areaIndex (4,5,8),true,(100047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[218, 0, 11, 6, 270, 27, 268],⟨areaIndex (0,1,8),true,(90149/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[4, 16, 238, 240, 243, 7],⟨areaIndex (2,4,7),true,(35401/250000)⟩⟩, .regular ⟨.polynomial 41,[249, 17],⟨areaIndex (1,3,5),true,(695579/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[240, 17],⟨areaIndex (2,3,5),true,(139187/200000)⟩⟩, .regular ⟨.polynomial 27,[3, 264, 252],⟨areaIndex (0,1,4),true,(183149/500000)⟩⟩,
   .regular ⟨.polynomial 43,[269, 7, 237],⟨areaIndex (0,3,5),true,(285763/1000000)⟩⟩, .regular ⟨.polynomial 29,[11, 255, 4],⟨areaIndex (1,2,4),true,(360061/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 254, 244],⟨areaIndex (1,2,8),true,(311457/1000000)⟩⟩, .regular ⟨.polynomial 31,[258, 257, 12],⟨areaIndex (1,3,4),true,(78727/250000)⟩⟩,
   .regular ⟨.polynomial 32,[257, 10, 9],⟨areaIndex (1,4,5),true,(212003/500000)⟩⟩, .regular ⟨.polynomial 3,[280, 269, 5, 169, 235],⟨areaIndex (0,1,9),true,(56207/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(56207/500000)⟩, ⟨areaIndex (1,4,5),true,(212003/500000)⟩, ⟨areaIndex (1,3,4),true,(78727/250000)⟩,
   ⟨areaIndex (1,2,8),true,(311457/1000000)⟩, ⟨areaIndex (1,2,4),true,(360061/1000000)⟩, ⟨areaIndex (0,3,5),true,(285763/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(183149/500000)⟩, ⟨areaIndex (2,3,5),true,(139187/200000)⟩, ⟨areaIndex (1,3,5),true,(695579/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(35401/250000)⟩, ⟨areaIndex (0,1,8),true,(90149/500000)⟩, ⟨areaIndex (4,5,8),true,(100047/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 33,[4, 254, 264, 256, 204],⟨areaIndex (1,2,3),true,(145421/1000000)⟩⟩, .regular ⟨.polynomial 8,[279, 260, 272, 5, 22],⟨areaIndex (2,4,8),true,(71543/500000)⟩⟩,
   .regular ⟨.polynomial 42,[281, 9, 7, 22, 234],⟨areaIndex (0,2,5),true,(26833/250000)⟩⟩, .regular ⟨.polynomial 45,[0, 246, 8, 25, 206],⟨areaIndex (0,5,8),true,(12471/125000)⟩⟩,
   .regular ⟨.polynomial 9,[24, 247, 12, 26, 207],⟨areaIndex (1,5,8),true,(28871/125000)⟩⟩, .regular ⟨.polynomial 44,[12, 264, 248, 9, 27, 7, 236],⟨areaIndex (2,3,8),true,(53009/250000)⟩⟩,
   .regular ⟨.polynomial 37,[256, 265, 254, 7, 28, 266, 239],⟨areaIndex (5,7,8),true,(95739/1000000)⟩⟩, .regular ⟨.polynomial 15,[263, 0, 253, 255, 14, 249, 236],⟨areaIndex (3,7,8),true,(96087/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[283, 4, 251],⟨areaIndex (0,3,5),true,(35721/125000)⟩⟩, .regular ⟨.polynomial 19,[270, 267, 1],⟨areaIndex (1,3,8),true,(282087/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[260, 258, 3],⟨areaIndex (2,5,8),true,(281739/1000000)⟩⟩, .regular ⟨.polynomial 22,[13],⟨areaIndex (0,1,4),false,(171273/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(171273/250000)⟩, ⟨areaIndex (2,5,8),true,(281739/1000000)⟩, ⟨areaIndex (1,3,8),true,(282087/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(35721/125000)⟩, ⟨areaIndex (3,7,8),true,(96087/1000000)⟩, ⟨areaIndex (5,7,8),true,(95739/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(53009/250000)⟩, ⟨areaIndex (1,5,8),true,(28871/125000)⟩, ⟨areaIndex (0,5,8),true,(12471/125000)⟩,
   ⟨areaIndex (0,2,5),true,(26833/250000)⟩, ⟨areaIndex (2,4,8),true,(71543/500000)⟩, ⟨areaIndex (1,2,3),true,(145421/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 40,[11],⟨areaIndex (1,2,5),true,(145421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[1, 272, 284, 23, 13, 247],⟨areaIndex (0,8,9),false,(625923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 253, 282, 283, 295, 17, 278],⟨areaIndex (1,2,7),true,(62729/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[247, 258, 10, 5, 2, 218],⟨areaIndex (2,5,8),false,(549761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[219, 259, 5, 10, 13, 7],⟨areaIndex (0,5,8),true,(24943/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[220, 260, 6, 11, 4, 25],⟨areaIndex (1,5,8),true,(3609/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[221, 261, 7, 12, 271, 264],⟨areaIndex (4,5,8),true,(6253/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 12, 267, 269, 272, 17],⟨areaIndex (2,4,7),true,(28321/200000)⟩⟩,
   .regular ⟨.polynomial 41,[278, 13],⟨areaIndex (1,3,5),true,(695589/1000000)⟩⟩, .regular ⟨.polynomial 26,[269, 13],⟨areaIndex (2,3,5),true,(695937/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[297, 5, 265],⟨areaIndex (0,3,5),true,(71443/250000)⟩⟩, .regular ⟨.polynomial 29,[8, 283, 3],⟨areaIndex (1,2,4),true,(360063/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(360063/1000000)⟩, ⟨areaIndex (0,3,5),true,(71443/250000)⟩, ⟨areaIndex (2,3,5),true,(695937/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(695589/1000000)⟩, ⟨areaIndex (2,4,7),true,(28321/200000)⟩, ⟨areaIndex (4,5,8),true,(6253/62500)⟩,
   ⟨areaIndex (1,5,8),true,(3609/15625)⟩, ⟨areaIndex (0,5,8),true,(24943/250000)⟩, ⟨areaIndex (2,5,8),false,(549761/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(62729/500000)⟩, ⟨areaIndex (0,8,9),false,(625923/1000000)⟩, ⟨areaIndex (1,2,5),true,(145421/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 32,[283, 6, 5],⟨areaIndex (1,4,5),true,(53003/125000)⟩⟩, .regular ⟨.polynomial 33,[1, 279, 289, 281, 229],⟨areaIndex (1,2,3),true,(72711/500000)⟩⟩,
   .regular ⟨.polynomial 8,[304, 285, 297, 2, 14],⟨areaIndex (2,4,8),true,(143087/1000000)⟩⟩, .regular ⟨.polynomial 42,[306, 5, 4, 14, 259],⟨areaIndex (0,2,5),true,(53667/500000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 271, 5, 17, 231],⟨areaIndex (0,5,8),true,(49887/500000)⟩⟩, .regular ⟨.polynomial 44,[7, 288, 272, 5, 18, 31, 260],⟨areaIndex (2,3,8),true,(5301/25000)⟩⟩,
   .regular ⟨.polynomial 37,[280, 289, 278, 5, 19, 290, 263],⟨areaIndex (5,7,8),true,(47871/500000)⟩⟩, .regular ⟨.polynomial 15,[287, 0, 277, 279, 9, 273, 260],⟨areaIndex (3,7,8),true,(12011/125000)⟩⟩,
   .regular ⟨.polynomial 38,[307, 3, 275],⟨areaIndex (0,3,5),true,(142887/500000)⟩⟩, .regular ⟨.polynomial 39,[283, 281, 2],⟨areaIndex (2,5,8),true,(140871/500000)⟩⟩,
   .regular ⟨.polynomial 40,[8],⟨areaIndex (1,2,5),true,(72711/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[238, 278, 1, 5, 7, 2],⟨areaIndex (0,5,8),true,(3991/40000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(3991/40000)⟩, ⟨areaIndex (1,2,5),true,(72711/500000)⟩, ⟨areaIndex (2,5,8),true,(140871/500000)⟩,
   ⟨areaIndex (0,3,5),true,(142887/500000)⟩, ⟨areaIndex (3,7,8),true,(12011/125000)⟩, ⟨areaIndex (5,7,8),true,(47871/500000)⟩,
   ⟨areaIndex (2,3,8),true,(5301/25000)⟩, ⟨areaIndex (0,5,8),true,(49887/500000)⟩, ⟨areaIndex (0,2,5),true,(53667/500000)⟩,
   ⟨areaIndex (2,4,8),true,(143087/1000000)⟩, ⟨areaIndex (1,2,3),true,(72711/500000)⟩, ⟨areaIndex (1,4,5),true,(53003/125000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[239, 279, 2, 6, 1, 15],⟨areaIndex (1,5,8),true,(115491/500000)⟩⟩, .regular ⟨.polynomial 26,[285, 5],⟨areaIndex (2,3,5),true,(347969/500000)⟩⟩,
   .regular ⟨.polynomial 43,[313, 2, 281],⟨areaIndex (0,3,5),true,(11431/40000)⟩⟩, .regular ⟨.polynomial 32,[298, 2, 20],⟨areaIndex (1,4,5),true,(42403/100000)⟩⟩,
   .regular ⟨.polynomial 42,[319, 2, 1, 5, 272],⟨areaIndex (0,2,5),true,(21467/200000)⟩⟩, .regular ⟨.polynomial 45,[0, 284, 2, 7, 244],⟨areaIndex (0,5,8),true,(1559/15625)⟩⟩,
   .regular ⟨.polynomial 37,[292, 301, 290, 2, 8, 302, 275],⟨areaIndex (5,7,8),true,(95743/1000000)⟩⟩, .regular ⟨.polynomial 38,[318, 1, 286],⟨areaIndex (0,3,5),true,(17861/62500)⟩⟩,
   .regular ⟨.polynomial 41,[302, 1],⟨areaIndex (1,3,5),true,(695593/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(695593/1000000)⟩, ⟨areaIndex (0,3,5),true,(17861/62500)⟩, ⟨areaIndex (5,7,8),true,(95743/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(1559/15625)⟩, ⟨areaIndex (0,2,5),true,(21467/200000)⟩, ⟨areaIndex (1,4,5),true,(42403/100000)⟩,
   ⟨areaIndex (0,3,5),true,(11431/40000)⟩, ⟨areaIndex (2,3,5),true,(347969/500000)⟩, ⟨areaIndex (1,5,8),true,(115491/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(17861/62500)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(1559/15625)⟩,
   ⟨areaIndex (1,2,4),true,(360063/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,3,5),true,(695593/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,4,7),true,(28321/200000)⟩, ⟨areaIndex (2,4,8),true,(143087/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state22.contains) = true := by decide +kernel
  intro e he
  exact hb23 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmppmmpStage0
