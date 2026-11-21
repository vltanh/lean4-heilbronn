module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpmmmppmmpmLp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmlpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(463351/1000000)), ((21139/200000),(201211/500000)), ((135501/250000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(458097/1000000)), ((614811/1000000),(1)), ((21133/200000),(675113/1000000)), ((119863/1000000),(774649/1000000)), ((227027/500000),(851449/1000000)), ((212863/1000000),(554559/1000000)), ((39739/200000),(60683/100000)), ((53647/125000),(444261/500000)), ((159939/200000),(1)), ((119863/1000000),(587447/1000000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (0,4,6) true,
   Bracket.fact (1,3,6) true, Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false,
   Bracket.fact (0,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (1,4,6) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (6,7,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (0,6,7) false, Bracket.fact (0,6,8) false, Bracket.fact (1,6,7) false,
   Bracket.fact (1,6,8) false, Bracket.fact (3,6,7) true, Bracket.fact (4,6,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(152980798489/250000000000)⟩, ⟨areaIndex (2,4,5),false,(15530420943/25000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,4,5),false,(458097/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,6,9),false,(327393/500000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(403188119289/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(9376942807/25000000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(21883231/40000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(339839788541/1000000000000)⟩, ⟨areaIndex (0,1,9),true,(19170768357/200000000000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (152980798489/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (15530420943/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (458097/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,6,9) false false
      [((-1),[6, 13]), ((1),[0, 6]), ((1),[7, 12]), ((-1),[0, 12])] (327393/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (403188119289/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (9376942807/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (21883231/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (339839788541/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (19170768357/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,5) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,1,4,6,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨9,0,1,4,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,0,2,5,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 4 2 5 8 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 4 3 5 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 4 8 0 5 7 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 5 9 0 4 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 5 9 1 2 4 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 5 9 1 4 7 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,4,5,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,4,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,7,8,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (1,2,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,4,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (2,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,5,8,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (1,2,4) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,4,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (2,5,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (4,5,9) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 0 6 1 4 5 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (1,7,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (0,5,8) 6

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (1,2,3) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def terms34 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   clause34_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 44, 18],⟨areaIndex (0,5,6),false,(217189/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 43, 14],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 40, 13],⟨areaIndex (0,5,7),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 3,[51, 44, 50, 47, 8],⟨areaIndex (0,1,4),true,(112183/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[53, 35, 0, 40, 8],⟨areaIndex (0,1,9),true,(96631/1000000)⟩⟩, .regular ⟨.polynomial 5,[40, 30, 37, 34, 9],⟨areaIndex (3,4,8),true,(110533/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[38, 30, 37, 31, 10],⟨areaIndex (4,8,9),true,(116627/1000000)⟩⟩, .regular ⟨.polynomial 7,[2, 31, 48, 43, 9],⟨areaIndex (0,2,9),true,(25579/250000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 23, 47, 39, 15],⟨areaIndex (1,5,9),true,(28893/50000)⟩⟩, .regular ⟨.polynomial 9,[1, 19, 48, 31, 7],⟨areaIndex (2,5,9),true,(292653/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[51, 19, 48, 3, 8],⟨areaIndex (4,7,9),true,(108607/1000000)⟩⟩, .regular ⟨.polynomial 11,[21, 57, 33, 56, 1, 53, 18],⟨areaIndex (2,5,8),true,(77637/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(77637/500000)⟩, ⟨areaIndex (4,7,9),true,(108607/1000000)⟩, ⟨areaIndex (2,5,9),true,(292653/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(28893/50000)⟩, ⟨areaIndex (0,2,9),true,(25579/250000)⟩, ⟨areaIndex (4,8,9),true,(116627/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(110533/1000000)⟩, ⟨areaIndex (0,1,9),true,(96631/1000000)⟩, ⟨areaIndex (0,1,4),true,(112183/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(694137/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,5,6),false,(217189/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[32, 36, 22, 41, 31, 37, 13],⟨areaIndex (3,8,9),true,(139687/1000000)⟩⟩, .regular ⟨.polynomial 13,[24, 55, 51, 29, 52, 27, 10],⟨areaIndex (4,8,9),true,(117901/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[57, 24, 28, 53, 56, 25, 14],⟨areaIndex (0,7,8),true,(16201/100000)⟩⟩, .regular ⟨.polynomial 15,[52, 25, 40, 6, 47, 5, 15],⟨areaIndex (1,2,8),true,(87351/500000)⟩⟩,
   .regular ⟨.polynomial 16,[49, 26, 30, 7, 48, 27, 16],⟨areaIndex (1,7,8),true,(144359/1000000)⟩⟩, .regular ⟨.polynomial 17,[25, 24, 56],⟨areaIndex (4,5,9),false,(294663/500000)⟩⟩,
   .regular ⟨.polynomial 18,[60, 3, 32],⟨areaIndex (0,4,7),true,(34801/100000)⟩⟩, .regular ⟨.polynomial 19,[4, 57, 28],⟨areaIndex (0,8,9),true,(34801/100000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 52, 45],⟨areaIndex (1,2,4),true,(180351/500000)⟩⟩, .regular ⟨.polynomial 21,[53, 4, 35],⟨areaIndex (1,4,7),true,(330359/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[47, 10, 38],⟨areaIndex (2,4,5),true,(170637/500000)⟩⟩, .regular ⟨.polynomial 23,[49, 46, 12],⟨areaIndex (2,4,9),true,(294607/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(294607/1000000)⟩, ⟨areaIndex (2,4,5),true,(170637/500000)⟩, ⟨areaIndex (1,4,7),true,(330359/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(180351/500000)⟩, ⟨areaIndex (0,8,9),true,(34801/100000)⟩, ⟨areaIndex (0,4,7),true,(34801/100000)⟩,
   ⟨areaIndex (4,5,9),false,(294663/500000)⟩, ⟨areaIndex (1,7,8),true,(144359/1000000)⟩, ⟨areaIndex (1,2,8),true,(87351/500000)⟩,
   ⟨areaIndex (0,7,8),true,(16201/100000)⟩, ⟨areaIndex (4,8,9),true,(117901/1000000)⟩, ⟨areaIndex (3,8,9),true,(139687/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[44, 11, 34],⟨areaIndex (3,5,9),true,(325687/1000000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,3,4),false,(329363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[33, 12, 6, 68, 75, 5, 62],⟨areaIndex (1,2,8),true,(3977/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[31, 52, 59, 0, 22, 19, 34],⟨areaIndex (0,8,9),false,(322649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,1,9, true⟩,[32, 53, 60, 1, 64, 30],⟨areaIndex (1,8,9),false,(668769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[33, 54, 61, 2, 60, 5],⟨areaIndex (4,8,9),true,(118497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[1, 39, 60, 13, 65, 24, 51],⟨areaIndex (3,4,7),true,(158583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[2, 40, 61, 14, 62, 1],⟨areaIndex (4,7,9),true,(112987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 1, 58, 59, 60, 9],⟨areaIndex (2,5,7),true,(146161/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 65, 58],⟨areaIndex (1,2,4),true,(7697/20000)⟩⟩,
   .regular ⟨.polynomial 27,[60, 57, 2],⟨areaIndex (2,4,9),true,(298987/1000000)⟩⟩, .regular ⟨.polynomial 28,[2, 58, 46],⟨areaIndex (2,5,9),true,(332161/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(332161/1000000)⟩, ⟨areaIndex (2,4,9),true,(298987/1000000)⟩, ⟨areaIndex (1,2,4),true,(7697/20000)⟩,
   ⟨areaIndex (2,5,7),true,(146161/1000000)⟩, ⟨areaIndex (4,7,9),true,(112987/1000000)⟩, ⟨areaIndex (3,4,7),true,(158583/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(118497/1000000)⟩, ⟨areaIndex (1,8,9),false,(668769/1000000)⟩, ⟨areaIndex (0,8,9),false,(322649/500000)⟩,
   ⟨areaIndex (1,2,8),true,(3977/20000)⟩, ⟨areaIndex (2,3,4),false,(329363/500000)⟩, ⟨areaIndex (3,5,9),true,(325687/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 29,[52, 6, 46],⟨areaIndex (4,5,9),true,(304497/1000000)⟩⟩, .regular ⟨.polynomial 3,[85, 78, 32, 81, 42],⟨areaIndex (0,1,4),true,(56147/500000)⟩⟩,
   .regular ⟨.polynomial 4,[87, 69, 0, 74, 42],⟨areaIndex (0,1,9),true,(19329/200000)⟩⟩, .regular ⟨.polynomial 6,[71, 4, 70, 64, 43],⟨areaIndex (4,8,9),true,(59511/500000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 5, 81, 76, 42],⟨areaIndex (0,2,9),true,(653/6250)⟩⟩, .regular ⟨.polynomial 8,[2, 4, 80, 72, 48],⟨areaIndex (1,5,9),true,(72583/125000)⟩⟩,
   .regular ⟨.polynomial 10,[83, 51, 80, 2, 14],⟨areaIndex (4,7,9),true,(29293/250000)⟩⟩, .regular ⟨.polynomial 12,[63, 8, 53, 72, 18, 68, 44],⟨areaIndex (3,8,9),true,(149669/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[25, 54, 58, 83, 86, 55, 26],⟨areaIndex (0,7,8),true,(22389/125000)⟩⟩, .regular ⟨.polynomial 15,[11, 55, 70, 3, 77, 9, 27],⟨areaIndex (1,2,8),true,(102391/500000)⟩⟩,
   .regular ⟨.polynomial 16,[24, 56, 60, 4, 78, 57, 28],⟨areaIndex (1,7,8),true,(79221/500000)⟩⟩, .regular ⟨.polynomial 18,[89, 2, 61],⟨areaIndex (0,4,7),true,(45639/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(45639/125000)⟩, ⟨areaIndex (1,7,8),true,(79221/500000)⟩, ⟨areaIndex (1,2,8),true,(102391/500000)⟩,
   ⟨areaIndex (0,7,8),true,(22389/125000)⟩, ⟨areaIndex (3,8,9),true,(149669/1000000)⟩, ⟨areaIndex (4,7,9),true,(29293/250000)⟩,
   ⟨areaIndex (1,5,9),true,(72583/125000)⟩, ⟨areaIndex (0,2,9),true,(653/6250)⟩, ⟨areaIndex (4,8,9),true,(59511/500000)⟩,
   ⟨areaIndex (0,1,9),true,(19329/200000)⟩, ⟨areaIndex (0,1,4),true,(56147/500000)⟩, ⟨areaIndex (4,5,9),true,(304497/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 19,[3, 86, 57],⟨areaIndex (0,8,9),true,(45639/125000)⟩⟩, .regular ⟨.polynomial 20,[3, 81, 74],⟨areaIndex (1,2,4),true,(195391/500000)⟩⟩,
   .regular ⟨.polynomial 21,[82, 3, 64],⟨areaIndex (1,4,7),true,(172221/500000)⟩⟩, .regular ⟨.polynomial 23,[77, 74, 8],⟨areaIndex (2,4,9),true,(75793/250000)⟩⟩,
   .regular ⟨.polynomial 24,[72, 8, 62],⟨areaIndex (3,5,9),true,(335669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[60, 13, 4, 95, 102, 3, 89],⟨areaIndex (1,2,8),true,(21653/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[58, 79, 86, 0, 15, 13, 61],⟨areaIndex (0,8,9),false,(645037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[59, 80, 87, 1, 86, 3],⟨areaIndex (4,8,9),true,(29881/250000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 88, 81],⟨areaIndex (1,2,4),true,(40253/100000)⟩⟩, .regular ⟨.polynomial 29,[73, 1, 67],⟨areaIndex (4,5,9),true,(76381/250000)⟩⟩,
   .regular ⟨.polynomial 7,[19, 6, 99, 94, 60],⟨areaIndex (0,2,9),true,(26233/250000)⟩⟩, .regular ⟨.polynomial 8,[20, 1, 98, 90, 66],⟨areaIndex (1,5,9),true,(580777/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(580777/1000000)⟩, ⟨areaIndex (0,2,9),true,(26233/250000)⟩, ⟨areaIndex (4,5,9),true,(76381/250000)⟩,
   ⟨areaIndex (1,2,4),true,(40253/100000)⟩, ⟨areaIndex (4,8,9),true,(29881/250000)⟩, ⟨areaIndex (0,8,9),false,(645037/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(21653/100000)⟩, ⟨areaIndex (3,5,9),true,(335669/1000000)⟩, ⟨areaIndex (2,4,9),true,(75793/250000)⟩,
   ⟨areaIndex (1,4,7),true,(172221/500000)⟩, ⟨areaIndex (1,2,4),true,(195391/500000)⟩, ⟨areaIndex (0,8,9),true,(45639/125000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 10,[101, 69, 98, 4, 5],⟨areaIndex (4,7,9),true,(29323/250000)⟩⟩, .regular ⟨.polynomial 30,[3, 109, 1, 105, 92, 101, 64],⟨areaIndex (0,6,9),true,(160411/500000)⟩⟩,
   .regular ⟨.polynomial 12,[82, 10, 72, 91, 9, 87, 63],⟨areaIndex (3,8,9),true,(151789/1000000)⟩⟩, .regular ⟨.polynomial 14,[15, 73, 77, 102, 105, 74, 45],⟨areaIndex (0,7,8),true,(181811/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[13, 74, 78, 4, 96, 75, 46],⟨areaIndex (1,7,8),true,(80341/500000)⟩⟩, .regular ⟨.polynomial 18,[107, 1, 79],⟨areaIndex (0,4,7),true,(367811/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[2, 104, 75],⟨areaIndex (0,8,9),true,(367811/1000000)⟩⟩, .regular ⟨.polynomial 31,[2, 97, 76],⟨areaIndex (1,8,9),true,(173341/500000)⟩⟩,
   .regular ⟨.polynomial 23,[94, 91, 7],⟨areaIndex (2,4,9),true,(75823/250000)⟩⟩, .regular ⟨.polynomial 24,[89, 6, 79],⟨areaIndex (3,5,9),true,(337789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[77, 14, 3, 112, 119, 13, 106],⟨areaIndex (1,2,8),true,(222353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[75, 96, 103, 0, 32, 12, 78],⟨areaIndex (0,8,9),false,(644983/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(644983/1000000)⟩, ⟨areaIndex (1,2,8),true,(222353/1000000)⟩, ⟨areaIndex (3,5,9),true,(337789/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(75823/250000)⟩, ⟨areaIndex (1,8,9),true,(173341/500000)⟩, ⟨areaIndex (0,8,9),true,(367811/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(367811/1000000)⟩, ⟨areaIndex (1,7,8),true,(80341/500000)⟩, ⟨areaIndex (0,7,8),true,(181811/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(151789/1000000)⟩, ⟨areaIndex (0,6,9),true,(160411/500000)⟩, ⟨areaIndex (4,7,9),true,(29323/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[76, 97, 104, 1, 103, 3],⟨areaIndex (4,8,9),true,(59769/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[75, 0, 5, 105, 121, 117, 11],⟨areaIndex (0,6,8),true,(116691/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[114, 0, 86],⟨areaIndex (0,5,8),true,(302691/1000000)⟩⟩, .regular ⟨.polynomial 26,[4, 107, 100],⟨areaIndex (1,2,4),true,(408353/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[37, 7, 117, 112, 78],⟨areaIndex (0,2,9),true,(20989/200000)⟩⟩, .regular ⟨.polynomial 10,[118, 86, 115, 4, 5],⟨areaIndex (4,7,9),true,(117303/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[98, 9, 88, 107, 8, 103, 79],⟨areaIndex (3,8,9),true,(1217/8000)⟩⟩, .regular ⟨.polynomial 14,[13, 89, 93, 118, 121, 90, 61],⟨areaIndex (0,7,8),true,(182237/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[122, 0, 94],⟨areaIndex (0,4,7),true,(368237/1000000)⟩⟩, .regular ⟨.polynomial 19,[1, 119, 90],⟨areaIndex (0,8,9),true,(368237/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[108, 105, 4],⟨areaIndex (2,4,9),true,(303303/1000000)⟩⟩, .regular ⟨.polynomial 24,[103, 4, 93],⟨areaIndex (3,5,9),true,(541/1600)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(541/1600)⟩, ⟨areaIndex (2,4,9),true,(303303/1000000)⟩, ⟨areaIndex (0,8,9),true,(368237/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(368237/1000000)⟩, ⟨areaIndex (0,7,8),true,(182237/1000000)⟩, ⟨areaIndex (3,8,9),true,(1217/8000)⟩,
   ⟨areaIndex (4,7,9),true,(117303/1000000)⟩, ⟨areaIndex (0,2,9),true,(20989/200000)⟩, ⟨areaIndex (1,2,4),true,(408353/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(302691/1000000)⟩, ⟨areaIndex (0,6,8),true,(116691/1000000)⟩, ⟨areaIndex (4,8,9),true,(59769/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[91, 11, 2, 126, 133, 8, 120],⟨areaIndex (1,2,8),true,(224939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[89, 110, 117, 0, 46, 8, 92],⟨areaIndex (0,8,9),false,(644981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[90, 111, 118, 1, 117, 3],⟨areaIndex (4,8,9),true,(5977/50000)⟩⟩, .regular ⟨.polynomial 26,[2, 119, 112],⟨areaIndex (1,2,4),true,(410939/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[104, 1, 98],⟨areaIndex (4,5,9),true,(15277/50000)⟩⟩, .regular ⟨.polynomial 10,[130, 98, 127, 2, 3],⟨areaIndex (4,7,9),true,(14663/125000)⟩⟩,
   .regular ⟨.polynomial 12,[110, 7, 100, 119, 6, 115, 91],⟨areaIndex (3,8,9),true,(152177/1000000)⟩⟩, .regular ⟨.polynomial 14,[10, 101, 105, 130, 133, 102, 73],⟨areaIndex (0,7,8),true,(5697/31250)⟩⟩,
   .regular ⟨.polynomial 18,[134, 0, 106],⟨areaIndex (0,4,7),true,(23019/62500)⟩⟩, .regular ⟨.polynomial 19,[1, 131, 102],⟨areaIndex (0,8,9),true,(23019/62500)⟩⟩,
   .regular ⟨.polynomial 23,[120, 117, 4],⟨areaIndex (2,4,9),true,(37913/125000)⟩⟩, .regular ⟨.polynomial 24,[115, 4, 105],⟨areaIndex (3,5,9),true,(338177/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(338177/1000000)⟩, ⟨areaIndex (2,4,9),true,(37913/125000)⟩, ⟨areaIndex (0,8,9),true,(23019/62500)⟩,
   ⟨areaIndex (0,4,7),true,(23019/62500)⟩, ⟨areaIndex (0,7,8),true,(5697/31250)⟩, ⟨areaIndex (3,8,9),true,(152177/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(14663/125000)⟩, ⟨areaIndex (4,5,9),true,(15277/50000)⟩, ⟨areaIndex (1,2,4),true,(410939/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(5977/50000)⟩, ⟨areaIndex (0,8,9),false,(644981/1000000)⟩, ⟨areaIndex (1,2,8),true,(224939/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[103, 9, 2, 138, 145, 8, 132],⟨areaIndex (1,2,8),true,(45209/200000)⟩⟩, .regular ⟨.polynomial 26,[0, 129, 122],⟨areaIndex (1,2,4),true,(82409/200000)⟩⟩,
   .regular ⟨.polynomial 12,[118, 3, 108, 127, 2, 123, 99],⟨areaIndex (3,8,9),true,(30437/200000)⟩⟩, .regular ⟨.polynomial 14,[6, 109, 113, 138, 141, 110, 81],⟨areaIndex (0,7,8),true,(36463/200000)⟩⟩,
   .regular ⟨.polynomial 18,[142, 0, 114],⟨areaIndex (0,4,7),true,(73663/200000)⟩⟩, .regular ⟨.polynomial 19,[1, 139, 110],⟨areaIndex (0,8,9),true,(73663/200000)⟩⟩,
   .regular ⟨.polynomial 24,[122, 3, 112],⟨areaIndex (3,5,9),true,(67637/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[110, 16, 1, 145, 152, 5, 139],⟨areaIndex (1,2,8),true,(14157/62500)⟩⟩,
   .regular ⟨.polynomial 26,[0, 136, 129],⟨areaIndex (1,2,4),true,(12891/31250)⟩⟩, .regular ⟨.polynomial 12,[125, 10, 115, 134, 2, 130, 106],⟨areaIndex (3,8,9),true,(76093/500000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 116, 120, 145, 148, 117, 88],⟨areaIndex (0,7,8),true,(182317/1000000)⟩⟩, .regular ⟨.polynomial 18,[149, 0, 121],⟨areaIndex (0,4,7),true,(368317/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(368317/1000000)⟩, ⟨areaIndex (0,7,8),true,(182317/1000000)⟩, ⟨areaIndex (3,8,9),true,(76093/500000)⟩,
   ⟨areaIndex (1,2,4),true,(12891/31250)⟩, ⟨areaIndex (1,2,8),true,(14157/62500)⟩, ⟨areaIndex (3,5,9),true,(67637/200000)⟩,
   ⟨areaIndex (0,8,9),true,(73663/200000)⟩, ⟨areaIndex (0,4,7),true,(73663/200000)⟩, ⟨areaIndex (0,7,8),true,(36463/200000)⟩,
   ⟨areaIndex (3,8,9),true,(30437/200000)⟩, ⟨areaIndex (1,2,4),true,(82409/200000)⟩, ⟨areaIndex (1,2,8),true,(45209/200000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 19,[1, 146, 117],⟨areaIndex (0,8,9),true,(368317/1000000)⟩⟩, .regular ⟨.polynomial 24,[129, 3, 119],⟨areaIndex (3,5,9),true,(169093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[117, 23, 1, 152, 159, 5, 146],⟨areaIndex (1,2,8),true,(56677/250000)⟩⟩, .regular ⟨.polynomial 26,[0, 143, 136],⟨areaIndex (1,2,4),true,(103177/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[119, 25, 3, 154, 161, 0, 148],⟨areaIndex (1,2,8),true,(22679/100000)⟩⟩, .regular ⟨.polynomial 26,[0, 145, 138],⟨areaIndex (1,2,4),true,(41279/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[121, 24, 152, 6, 163, 0, 150],⟨areaIndex (1,2,7),true,(12679/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[122, 28, 6, 157, 164, 1, 151],⟨areaIndex (1,2,8),true,(28353/125000)⟩⟩,
   .regular ⟨.polynomial 33,[1, 150, 143],⟨areaIndex (1,2,3),true,(31279/100000)⟩⟩, .regular ⟨.polynomial 26,[1, 149, 142],⟨areaIndex (1,2,4),true,(51603/125000)⟩⟩,
   .regular ⟨.polynomial 34,[1],⟨areaIndex (1,2,5),true,(31279/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,2, false⟩,[127, 137, 159, 163, 168, 1, 0],⟨areaIndex (1,2,6),true,(54367/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(54367/250000)⟩, ⟨areaIndex (1,2,5),true,(31279/100000)⟩, ⟨areaIndex (1,2,4),true,(51603/125000)⟩,
   ⟨areaIndex (1,2,3),true,(31279/100000)⟩, ⟨areaIndex (1,2,8),true,(28353/125000)⟩, ⟨areaIndex (1,2,7),true,(12679/100000)⟩,
   ⟨areaIndex (1,2,4),true,(41279/100000)⟩, ⟨areaIndex (1,2,8),true,(22679/100000)⟩, ⟨areaIndex (1,2,4),true,(103177/250000)⟩,
   ⟨areaIndex (1,2,8),true,(56677/250000)⟩, ⟨areaIndex (3,5,9),true,(169093/500000)⟩, ⟨areaIndex (0,8,9),true,(368317/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,5,6),false,(217189/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(302691/1000000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,8,9),true,(368317/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(54367/250000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(169093/500000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(15277/50000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hsub : exported.all (state9.contains) = true := by decide +kernel
  intro e he
  exact hb10 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmlpStage0
