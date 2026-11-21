module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpppmpmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(285409/500000)), ((21139/200000),(65739/125000)), ((5767/12500),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((114429/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((246533/1000000),(181481/250000)), ((212863/1000000),(128743/200000)), ((50663/200000),(907/1000)), ((45259/100000),(441721/500000)), ((159939/200000),(1)), ((119863/1000000),(150141/250000))]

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
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(37611979753/50000000000)⟩, ⟨areaIndex (2,3,5),false,(11963669/12500000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,9),false,(58245849681/125000000000)⟩,
   ⟨areaIndex (1,2,8),false,(171361686461/250000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(298520694721/500000000000)⟩, ⟨areaIndex (0,2,8),false,(24791689189/31250000000)⟩, ⟨areaIndex (0,2,4),false,(846296644443/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (37611979753/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (11963669/12500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (58245849681/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (171361686461/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (298520694721/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (24791689189/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 9 1 4 7 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 7 1 3 5 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 9 1 3 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 5 1 2 4 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 8 0 1 4 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,4,8,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,4,8,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,7,8,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (2,3,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,1,3) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,3,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (1,2,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,2,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,4,5) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,4,9) 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 0 7 1 2 4 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 4 1 3 5 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def terms36 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation37 : Relation := .fan (2,3,4) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 1 7 2 3 5 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 2 4 1 5 7 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (2,5,7,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (3,5,7,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def terms43 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .affine (1,2,4,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 46, 14],⟨areaIndex (0,4,7),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 49, 14],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 40, 21],⟨areaIndex (1,5,8),false,(618171/1000000)⟩⟩, .regular ⟨.polynomial 3,[58, 38, 56, 45, 10],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 41, 46, 45, 6],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 24, 43, 38, 8],⟨areaIndex (2,3,8),true,(205051/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[57, 19, 53, 35, 6],⟨areaIndex (0,4,8),true,(30073/250000)⟩⟩, .regular ⟨.polynomial 7,[52, 20, 42, 36, 7],⟨areaIndex (1,4,8),true,(30073/250000)⟩⟩,
   .regular ⟨.polynomial 8,[57, 22, 54, 31, 7],⟨areaIndex (3,7,9),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 9,[5, 37, 56, 51, 11],⟨areaIndex (0,2,9),true,(102073/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 24, 56, 45, 18],⟨areaIndex (1,7,9),true,(103717/1000000)⟩⟩, .regular ⟨.polynomial 11,[53, 32, 46, 43, 11],⟨areaIndex (1,3,9),true,(97297/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(97297/1000000)⟩, ⟨areaIndex (1,7,9),true,(103717/1000000)⟩, ⟨areaIndex (0,2,9),true,(102073/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(51063/500000)⟩, ⟨areaIndex (1,4,8),true,(30073/250000)⟩, ⟨areaIndex (0,4,8),true,(30073/250000)⟩,
   ⟨areaIndex (2,3,8),true,(205051/1000000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (0,1,9),true,(47927/500000)⟩,
   ⟨areaIndex (1,5,8),false,(618171/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,4,7),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[27, 8, 46, 59, 4, 58, 10],⟨areaIndex (1,4,7),true,(6097/50000)⟩⟩, .regular ⟨.polynomial 13,[53, 38, 32, 57, 51, 40, 10],⟨areaIndex (2,3,7),true,(160373/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[36, 56, 6, 46, 52, 42, 18],⟨areaIndex (2,8,9),true,(109221/1000000)⟩⟩, .regular ⟨.polynomial 15,[60, 34, 44, 55, 58, 39, 16],⟨areaIndex (1,4,8),true,(24331/200000)⟩⟩,
   .regular ⟨.polynomial 16,[69, 28, 63, 50, 12, 31, 18],⟨areaIndex (0,7,8),true,(93129/1000000)⟩⟩, .regular ⟨.polynomial 17,[66, 63, 8],⟨areaIndex (0,3,9),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 26, 31],⟨areaIndex (0,8,9),false,(133369/200000)⟩⟩, .regular ⟨.polynomial 19,[3, 21, 32],⟨areaIndex (1,8,9),false,(13593/20000)⟩⟩,
   .regular ⟨.polynomial 20,[54, 9, 32],⟨areaIndex (1,8,9),true,(289717/1000000)⟩⟩, .regular ⟨.polynomial 21,[15, 50, 43],⟨areaIndex (2,3,4),true,(391051/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[51, 7, 35],⟨areaIndex (2,4,9),true,(295221/1000000)⟩⟩, .regular ⟨.polynomial 23,[47],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,4,9),true,(295221/1000000)⟩, ⟨areaIndex (2,3,4),true,(391051/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(289717/1000000)⟩, ⟨areaIndex (1,8,9),false,(13593/20000)⟩, ⟨areaIndex (0,8,9),false,(133369/200000)⟩,
   ⟨areaIndex (0,3,9),true,(144063/500000)⟩, ⟨areaIndex (0,7,8),true,(93129/1000000)⟩, ⟨areaIndex (1,4,8),true,(24331/200000)⟩,
   ⟨areaIndex (2,8,9),true,(109221/1000000)⟩, ⟨areaIndex (2,3,7),true,(160373/1000000)⟩, ⟨areaIndex (1,4,7),true,(6097/50000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[57],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,4,5),false,(608949/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[57],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[37, 52, 10, 77, 9, 59, 44],⟨areaIndex (3,7,9),true,(115873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 40, 74, 11, 83, 71, 70],⟨areaIndex (1,2,7),true,(5947/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[35, 54, 63, 0, 65, 60, 45],⟨areaIndex (4,5,7),true,(59979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[34, 52, 14, 68, 72, 62, 7],⟨areaIndex (2,8,9),true,(156087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[11, 43, 20, 65, 84, 24, 78],⟨areaIndex (0,4,7),true,(188423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 52, 59, 18, 87, 86, 84],⟨areaIndex (0,1,7),true,(112071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[9, 52, 59, 27, 28, 36],⟨areaIndex (1,3,8),false,(143421/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 4, 61, 64, 12, 67],⟨areaIndex (2,3,7),true,(165711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 5, 62, 65, 8, 10],⟨areaIndex (3,4,7),false,(136877/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(136877/250000)⟩, ⟨areaIndex (2,3,7),true,(165711/1000000)⟩, ⟨areaIndex (1,3,8),false,(143421/250000)⟩,
   ⟨areaIndex (0,1,7),true,(112071/1000000)⟩, ⟨areaIndex (0,4,7),true,(188423/1000000)⟩, ⟨areaIndex (2,8,9),true,(156087/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(59979/500000)⟩, ⟨areaIndex (1,2,7),true,(5947/50000)⟩, ⟨areaIndex (3,7,9),true,(115873/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(608949/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[36, 49, 5, 65, 47, 45],⟨areaIndex (0,2,8),false,(710853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[37, 50, 6, 66, 27, 45],⟨areaIndex (0,8,9),false,(324947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[38, 51, 7, 67, 45, 43],⟨areaIndex (1,2,8),false,(160411/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[3, 54, 57, 61, 80, 26],⟨areaIndex (1,4,8),true,(34649/250000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 89, 79],⟨areaIndex (0,1,3),true,(298071/1000000)⟩⟩, .regular ⟨.polynomial 26,[90, 87, 13],⟨areaIndex (0,3,9),true,(301873/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[50, 10, 88],⟨areaIndex (4,7,9),false,(299357/500000)⟩⟩, .regular ⟨.polynomial 27,[14, 30, 73],⟨areaIndex (1,2,4),true,(8347/25000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 78, 69],⟨areaIndex (1,2,8),true,(15247/50000)⟩⟩, .regular ⟨.polynomial 29,[75, 72, 15],⟨areaIndex (2,4,5),true,(152979/500000)⟩⟩,
   .regular ⟨.polynomial 30,[75, 15, 59],⟨areaIndex (2,4,9),true,(342087/1000000)⟩⟩, .regular ⟨.polynomial 4,[3, 35, 89, 88, 49],⟨areaIndex (1,2,3),true,(54247/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(54247/500000)⟩, ⟨areaIndex (2,4,9),true,(342087/1000000)⟩, ⟨areaIndex (2,4,5),true,(152979/500000)⟩,
   ⟨areaIndex (1,2,8),true,(15247/50000)⟩, ⟨areaIndex (1,2,4),true,(8347/25000)⟩, ⟨areaIndex (4,7,9),false,(299357/500000)⟩,
   ⟨areaIndex (0,3,9),true,(301873/1000000)⟩, ⟨areaIndex (0,1,3),true,(298071/1000000)⟩, ⟨areaIndex (1,4,8),true,(34649/250000)⟩,
   ⟨areaIndex (1,2,8),false,(160411/250000)⟩, ⟨areaIndex (0,8,9),false,(324947/500000)⟩, ⟨areaIndex (0,2,8),false,(710853/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[89, 82, 87, 8, 14],⟨areaIndex (1,4,7),true,(33743/250000)⟩⟩, .regular ⟨.polynomial 5,[1, 68, 87, 82, 52],⟨areaIndex (2,3,8),true,(102869/500000)⟩⟩,
   .regular ⟨.polynomial 32,[18, 63, 97, 65, 7],⟨areaIndex (0,4,8),true,(137069/1000000)⟩⟩, .regular ⟨.polynomial 33,[92, 66, 2, 73, 15],⟨areaIndex (1,4,8),true,(140809/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 98, 5, 19, 94, 20, 54],⟨areaIndex (0,2,7),true,(3037/31250)⟩⟩, .regular ⟨.polynomial 35,[93, 82, 72, 9, 91, 7, 26],⟨areaIndex (1,5,8),true,(250977/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[2, 56, 67],⟨areaIndex (1,8,9),false,(41281/62500)⟩⟩, .regular ⟨.polynomial 21,[5, 84, 77],⟨areaIndex (2,3,4),true,(195869/500000)⟩⟩,
   .support 36 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [11, 22] ⟨areaIndex (1,2,3),true,(133933/1000000)⟩, .regular ⟨.polynomial 24,[1],⟨areaIndex (2,4,5),false,(304131/500000)⟩⟩,
   .regular ⟨.polynomial 24,[12],⟨areaIndex (2,3,4),false,(347021/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[22, 84, 42, 6, 17, 91, 76],⟨areaIndex (3,7,9),true,(60163/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(60163/500000)⟩, ⟨areaIndex (2,3,4),false,(347021/500000)⟩, ⟨areaIndex (2,4,5),false,(304131/500000)⟩,
   ⟨areaIndex (1,2,3),true,(133933/1000000)⟩, ⟨areaIndex (2,3,4),true,(195869/500000)⟩, ⟨areaIndex (1,8,9),false,(41281/62500)⟩,
   ⟨areaIndex (1,5,8),true,(250977/1000000)⟩, ⟨areaIndex (0,2,7),true,(3037/31250)⟩, ⟨areaIndex (1,4,8),true,(140809/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(137069/1000000)⟩, ⟨areaIndex (2,3,8),true,(102869/500000)⟩, ⟨areaIndex (1,4,7),true,(33743/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[22, 72, 106, 43, 115, 15, 102],⟨areaIndex (1,2,7),true,(1927/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[22, 86, 95, 0, 97, 15, 77],⟨areaIndex (4,5,7),true,(62853/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[66, 84, 10, 100, 104, 94, 15],⟨areaIndex (2,8,9),true,(42677/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[66, 82, 9, 101, 6, 96],⟨areaIndex (2,3,8),true,(208127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[30, 82, 98, 103, 105, 12],⟨areaIndex (1,4,7),true,(135331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[67, 78, 44, 13, 120, 76, 74],⟨areaIndex (0,2,8),false,(709373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[68, 79, 45, 14, 62, 74],⟨areaIndex (0,8,9),false,(128013/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[12, 79, 56, 101, 120, 16, 114],⟨areaIndex (0,4,7),true,(12091/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[9, 90, 97, 4, 9],⟨areaIndex (2,3,8),false,(254021/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[45, 89, 96, 34, 124, 28, 121],⟨areaIndex (0,1,7),true,(114027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[46, 89, 96, 6, 13, 73],⟨areaIndex (1,3,8),false,(285163/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 9, 98, 101, 12, 46],⟨areaIndex (3,4,7),false,(264299/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(264299/500000)⟩, ⟨areaIndex (1,3,8),false,(285163/500000)⟩, ⟨areaIndex (0,1,7),true,(114027/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(254021/500000)⟩, ⟨areaIndex (0,4,7),true,(12091/62500)⟩, ⟨areaIndex (0,8,9),false,(128013/200000)⟩,
   ⟨areaIndex (0,2,8),false,(709373/1000000)⟩, ⟨areaIndex (1,4,7),true,(135331/1000000)⟩, ⟨areaIndex (2,3,8),true,(208127/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(42677/250000)⟩, ⟨areaIndex (4,5,7),true,(62853/500000)⟩, ⟨areaIndex (1,2,7),true,(1927/15625)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[0, 87, 90, 94, 113, 7],⟨areaIndex (1,4,8),true,(14591/100000)⟩⟩, .regular ⟨.polynomial 25,[3, 122, 112],⟨areaIndex (0,1,3),true,(300027/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[123, 120, 14],⟨areaIndex (0,3,9),true,(153163/500000)⟩⟩, .regular ⟨.polynomial 0,[83, 7, 121],⟨areaIndex (4,7,9),false,(593681/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[15, 11, 106],⟨areaIndex (1,2,4),true,(351659/1000000)⟩⟩, .regular ⟨.polynomial 28,[16, 111, 102],⟨areaIndex (1,2,8),true,(19333/62500)⟩⟩,
   .regular ⟨.polynomial 37,[14, 107, 100],⟨areaIndex (2,3,4),true,(394127/1000000)⟩⟩, .regular ⟨.polynomial 29,[109, 106, 17],⟨areaIndex (2,4,5),true,(155853/500000)⟩⟩,
   .regular ⟨.polynomial 30,[109, 17, 93],⟨areaIndex (2,4,9),true,(89177/250000)⟩⟩, .regular ⟨.polynomial 31,[122, 115, 120, 8, 10],⟨areaIndex (1,4,7),true,(136959/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 109, 115, 112, 24],⟨areaIndex (2,3,7),true,(5199/31250)⟩⟩, .regular ⟨.polynomial 32,[15, 96, 130, 98, 7],⟨areaIndex (0,4,8),true,(139019/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(139019/1000000)⟩, ⟨areaIndex (2,3,7),true,(5199/31250)⟩, ⟨areaIndex (1,4,7),true,(136959/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(89177/250000)⟩, ⟨areaIndex (2,4,5),true,(155853/500000)⟩, ⟨areaIndex (2,3,4),true,(394127/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(19333/62500)⟩, ⟨areaIndex (1,2,4),true,(351659/1000000)⟩, ⟨areaIndex (4,7,9),false,(593681/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(153163/500000)⟩, ⟨areaIndex (0,1,3),true,(300027/1000000)⟩, ⟨areaIndex (1,4,8),true,(14591/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 33,[125, 99, 2, 106, 12],⟨areaIndex (1,4,8),true,(36549/250000)⟩⟩, .regular ⟨.polynomial 34,[8, 131, 4, 15, 127, 17, 87],⟨areaIndex (0,2,7),true,(12771/125000)⟩⟩,
   .regular ⟨.polynomial 39,[119, 120, 105, 25, 112, 125, 17],⟨areaIndex (1,5,7),true,(200689/1000000)⟩⟩, .regular ⟨.polynomial 35,[127, 116, 106, 10, 125, 7, 28],⟨areaIndex (1,5,8),true,(265419/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[1, 117, 122, 8, 0, 118, 95],⟨areaIndex (5,7,8),true,(93231/1000000)⟩⟩, .regular ⟨.polynomial 19,[4, 91, 102],⟨areaIndex (1,8,9),false,(655109/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[117, 115, 1],⟨areaIndex (2,5,8),true,(279231/1000000)⟩⟩, .regular ⟨.polynomial 42,[110, 109, 2],⟨areaIndex (3,5,7),true,(279231/1000000)⟩⟩,
   .support 36 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [14, 21] ⟨areaIndex (1,2,3),true,(34219/250000)⟩, .regular ⟨.polynomial 24,[14],⟨areaIndex (2,4,5),false,(605873/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[14],⟨areaIndex (2,3,4),false,(344147/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[29, 120, 78, 9, 20, 127, 112],⟨areaIndex (3,7,9),true,(120967/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(120967/1000000)⟩, ⟨areaIndex (2,3,4),false,(344147/500000)⟩, ⟨areaIndex (2,4,5),false,(605873/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(34219/250000)⟩, ⟨areaIndex (3,5,7),true,(279231/1000000)⟩, ⟨areaIndex (2,5,8),true,(279231/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(655109/1000000)⟩, ⟨areaIndex (5,7,8),true,(93231/1000000)⟩, ⟨areaIndex (1,5,8),true,(265419/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(200689/1000000)⟩, ⟨areaIndex (0,2,7),true,(12771/125000)⟩, ⟨areaIndex (1,4,8),true,(36549/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[29, 108, 142, 79, 151, 18, 138],⟨areaIndex (1,2,7),true,(124431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[58, 122, 131, 0, 133, 17, 113],⟨areaIndex (4,5,7),true,(126539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[102, 120, 13, 136, 140, 130, 17],⟨areaIndex (2,8,9),true,(17527/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[102, 118, 11, 137, 6, 132],⟨areaIndex (2,3,8),true,(52101/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[29, 118, 134, 139, 141, 15],⟨areaIndex (1,4,7),true,(68503/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[103, 114, 80, 16, 156, 112, 110],⟨areaIndex (0,2,8),false,(22121/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[104, 115, 81, 17, 98, 110],⟨areaIndex (0,8,9),false,(634763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[13, 115, 92, 137, 156, 19, 150],⟨areaIndex (0,4,7),true,(194487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[9, 126, 133, 4, 9],⟨areaIndex (2,3,8),false,(251147/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[81, 13, 132, 22, 160, 31, 157],⟨areaIndex (0,1,7),true,(114227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[82, 125, 15, 6, 13, 109],⟨areaIndex (1,3,8),false,(142443/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 9, 134, 137, 12, 82],⟨areaIndex (3,4,7),false,(261981/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(261981/500000)⟩, ⟨areaIndex (1,3,8),false,(142443/250000)⟩, ⟨areaIndex (0,1,7),true,(114227/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(251147/500000)⟩, ⟨areaIndex (0,4,7),true,(194487/1000000)⟩, ⟨areaIndex (0,8,9),false,(634763/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(22121/31250)⟩, ⟨areaIndex (1,4,7),true,(68503/500000)⟩, ⟨areaIndex (2,3,8),true,(52101/250000)⟩,
   ⟨areaIndex (2,8,9),true,(17527/100000)⟩, ⟨areaIndex (4,5,7),true,(126539/1000000)⟩, ⟨areaIndex (1,2,7),true,(124431/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[0, 123, 126, 130, 149, 7],⟨areaIndex (1,4,8),true,(73749/500000)⟩⟩, .regular ⟨.polynomial 25,[3, 158, 148],⟨areaIndex (0,1,3),true,(300227/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[159, 156, 14],⟨areaIndex (0,3,9),true,(306967/1000000)⟩⟩, .regular ⟨.polynomial 0,[119, 7, 157],⟨areaIndex (4,7,9),false,(11853/20000)⟩⟩,
   .regular ⟨.polynomial 27,[15, 11, 142],⟨areaIndex (1,2,4),true,(354437/1000000)⟩⟩, .regular ⟨.polynomial 28,[16, 147, 138],⟨areaIndex (1,2,8),true,(310431/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 143, 136],⟨areaIndex (2,3,4),true,(98601/250000)⟩⟩, .regular ⟨.polynomial 29,[145, 142, 17],⟨areaIndex (2,4,5),true,(312539/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[145, 17, 129],⟨areaIndex (2,4,9),true,(36127/100000)⟩⟩, .regular ⟨.polynomial 31,[158, 151, 156, 8, 10],⟨areaIndex (1,4,7),true,(137351/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 145, 151, 148, 24],⟨areaIndex (2,3,7),true,(167067/1000000)⟩⟩, .regular ⟨.polynomial 32,[15, 132, 166, 134, 7],⟨areaIndex (0,4,8),true,(139423/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(139423/1000000)⟩, ⟨areaIndex (2,3,7),true,(167067/1000000)⟩, ⟨areaIndex (1,4,7),true,(137351/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(36127/100000)⟩, ⟨areaIndex (2,4,5),true,(312539/1000000)⟩, ⟨areaIndex (2,3,4),true,(98601/250000)⟩,
   ⟨areaIndex (1,2,8),true,(310431/1000000)⟩, ⟨areaIndex (1,2,4),true,(354437/1000000)⟩, ⟨areaIndex (4,7,9),false,(11853/20000)⟩,
   ⟨areaIndex (0,3,9),true,(306967/1000000)⟩, ⟨areaIndex (0,1,3),true,(300227/1000000)⟩, ⟨areaIndex (1,4,8),true,(73749/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 33,[161, 135, 2, 142, 12],⟨areaIndex (1,4,8),true,(147559/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 167, 4, 15, 163, 17, 123],⟨areaIndex (0,2,7),true,(103227/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[155, 156, 141, 25, 31, 161, 17],⟨areaIndex (1,5,7),true,(6351/31250)⟩⟩, .regular ⟨.polynomial 35,[163, 152, 142, 10, 161, 7, 28],⟨areaIndex (1,5,8),true,(268349/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[1, 153, 158, 8, 0, 154, 131],⟨areaIndex (5,7,8),true,(93987/1000000)⟩⟩, .regular ⟨.polynomial 19,[4, 127, 138],⟨areaIndex (1,8,9),false,(326873/500000)⟩⟩,
   .regular ⟨.polynomial 41,[153, 151, 1],⟨areaIndex (2,5,8),true,(279987/1000000)⟩⟩, .regular ⟨.polynomial 42,[146, 145, 2],⟨areaIndex (3,5,7),true,(279987/1000000)⟩⟩,
   .support 36 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [14, 21] ⟨areaIndex (1,2,3),true,(34383/250000)⟩, .regular ⟨.polynomial 24,[14],⟨areaIndex (2,4,5),false,(151399/250000)⟩⟩,
   .regular ⟨.polynomial 24,[14],⟨areaIndex (2,3,4),false,(687461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[29, 156, 114, 9, 20, 163, 148],⟨areaIndex (3,7,9),true,(12111/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(12111/100000)⟩, ⟨areaIndex (2,3,4),false,(687461/1000000)⟩, ⟨areaIndex (2,4,5),false,(151399/250000)⟩,
   ⟨areaIndex (1,2,3),true,(34383/250000)⟩, ⟨areaIndex (3,5,7),true,(279987/1000000)⟩, ⟨areaIndex (2,5,8),true,(279987/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(326873/500000)⟩, ⟨areaIndex (5,7,8),true,(93987/1000000)⟩, ⟨areaIndex (1,5,8),true,(268349/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(6351/31250)⟩, ⟨areaIndex (0,2,7),true,(103227/1000000)⟩, ⟨areaIndex (1,4,8),true,(147559/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[29, 144, 178, 115, 187, 18, 174],⟨areaIndex (1,2,7),true,(15607/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[94, 158, 167, 0, 169, 17, 149],⟨areaIndex (4,5,7),true,(6333/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[138, 156, 13, 172, 176, 166, 17],⟨areaIndex (2,8,9),true,(176693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[138, 154, 11, 173, 6, 168],⟨areaIndex (2,3,8),true,(41693/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[29, 154, 170, 175, 177, 15],⟨areaIndex (1,4,7),true,(137361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[139, 150, 116, 16, 192, 148, 146],⟨areaIndex (0,2,8),false,(176873/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[140, 151, 117, 17, 134, 146],⟨areaIndex (0,8,9),false,(316711/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[13, 151, 128, 173, 192, 19, 186],⟨areaIndex (0,4,7),true,(12171/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[9, 162, 169, 4, 9],⟨areaIndex (2,3,8),false,(501461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[117, 13, 168, 22, 196, 31, 193],⟨areaIndex (0,1,7),true,(14281/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[118, 161, 15, 6, 13, 145],⟨areaIndex (1,3,8),false,(7111/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 9, 170, 173, 12, 118],⟨areaIndex (3,4,7),false,(52331/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(52331/100000)⟩, ⟨areaIndex (1,3,8),false,(7111/12500)⟩, ⟨areaIndex (0,1,7),true,(14281/125000)⟩,
   ⟨areaIndex (2,3,8),false,(501461/1000000)⟩, ⟨areaIndex (0,4,7),true,(12171/62500)⟩, ⟨areaIndex (0,8,9),false,(316711/500000)⟩,
   ⟨areaIndex (0,2,8),false,(176873/250000)⟩, ⟨areaIndex (1,4,7),true,(137361/1000000)⟩, ⟨areaIndex (2,3,8),true,(41693/200000)⟩,
   ⟨areaIndex (2,8,9),true,(176693/1000000)⟩, ⟨areaIndex (4,5,7),true,(6333/50000)⟩, ⟨areaIndex (1,2,7),true,(15607/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[0, 159, 162, 166, 185, 7],⟨areaIndex (1,4,8),true,(29549/200000)⟩⟩, .regular ⟨.polynomial 25,[3, 194, 184],⟨areaIndex (0,1,3),true,(37531/125000)⟩⟩,
   .regular ⟨.polynomial 26,[195, 192, 14],⟨areaIndex (0,3,9),true,(30711/100000)⟩⟩, .regular ⟨.polynomial 0,[155, 7, 193],⟨areaIndex (4,7,9),false,(592401/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[15, 11, 178],⟨areaIndex (1,2,4),true,(355217/1000000)⟩⟩, .regular ⟨.polynomial 28,[16, 183, 174],⟨areaIndex (1,2,8),true,(38857/125000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 179, 172],⟨areaIndex (2,3,4),true,(78893/200000)⟩⟩, .regular ⟨.polynomial 29,[181, 178, 17],⟨areaIndex (2,4,5),true,(15633/50000)⟩⟩,
   .regular ⟨.polynomial 30,[181, 17, 165],⟨areaIndex (2,4,9),true,(362693/1000000)⟩⟩, .regular ⟨.polynomial 31,[194, 187, 192, 8, 10],⟨areaIndex (1,4,7),true,(137607/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 181, 187, 184, 24],⟨areaIndex (2,3,7),true,(167153/1000000)⟩⟩, .regular ⟨.polynomial 32,[15, 168, 202, 170, 7],⟨areaIndex (0,4,8),true,(139521/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(139521/1000000)⟩, ⟨areaIndex (2,3,7),true,(167153/1000000)⟩, ⟨areaIndex (1,4,7),true,(137607/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(362693/1000000)⟩, ⟨areaIndex (2,4,5),true,(15633/50000)⟩, ⟨areaIndex (2,3,4),true,(78893/200000)⟩,
   ⟨areaIndex (1,2,8),true,(38857/125000)⟩, ⟨areaIndex (1,2,4),true,(355217/1000000)⟩, ⟨areaIndex (4,7,9),false,(592401/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(30711/100000)⟩, ⟨areaIndex (0,1,3),true,(37531/125000)⟩, ⟨areaIndex (1,4,8),true,(29549/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 33,[197, 171, 2, 178, 12],⟨areaIndex (1,4,8),true,(36947/250000)⟩⟩, .regular ⟨.polynomial 34,[8, 203, 4, 15, 199, 17, 159],⟨areaIndex (0,2,7),true,(25881/250000)⟩⟩,
   .regular ⟨.polynomial 12,[173, 154, 192, 205, 1, 204, 19],⟨areaIndex (1,4,7),true,(68833/500000)⟩⟩, .regular ⟨.polynomial 39,[192, 193, 178, 26, 32, 198, 18],⟨areaIndex (1,5,7),true,(203789/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[200, 189, 179, 11, 198, 8, 29],⟨areaIndex (1,5,8),true,(67207/250000)⟩⟩, .regular ⟨.polynomial 40,[1, 190, 195, 9, 0, 191, 168],⟨areaIndex (5,7,8),true,(47063/500000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 164, 175],⟨areaIndex (1,8,9),false,(653517/1000000)⟩⟩, .regular ⟨.polynomial 41,[190, 188, 1],⟨areaIndex (2,5,8),true,(140063/500000)⟩⟩,
   .regular ⟨.polynomial 42,[183, 182, 2],⟨areaIndex (3,5,7),true,(140063/500000)⟩⟩, .support 36 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [15, 22] ⟨areaIndex (1,2,3),true,(17249/125000)⟩,
   .regular ⟨.polynomial 24,[15],⟨areaIndex (2,4,5),false,(121107/200000)⟩⟩, .regular ⟨.polynomial 24,[15],⟨areaIndex (2,3,4),false,(34367/50000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(34367/50000)⟩, ⟨areaIndex (2,4,5),false,(121107/200000)⟩, ⟨areaIndex (1,2,3),true,(17249/125000)⟩,
   ⟨areaIndex (3,5,7),true,(140063/500000)⟩, ⟨areaIndex (2,5,8),true,(140063/500000)⟩, ⟨areaIndex (1,8,9),false,(653517/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(47063/500000)⟩, ⟨areaIndex (1,5,8),true,(67207/250000)⟩, ⟨areaIndex (1,5,7),true,(203789/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(68833/500000)⟩, ⟨areaIndex (0,2,7),true,(25881/250000)⟩, ⟨areaIndex (1,4,8),true,(36947/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[30, 193, 151, 10, 21, 200, 185],⟨areaIndex (3,7,9),true,(15143/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[30, 181, 215, 152, 224, 19, 211],⟨areaIndex (1,2,7),true,(24997/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[131, 195, 204, 0, 206, 18, 186],⟨areaIndex (4,5,7),true,(126677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[175, 193, 14, 209, 213, 203, 18],⟨areaIndex (2,8,9),true,(177137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[175, 191, 11, 210, 6, 205],⟨areaIndex (2,3,8),true,(52127/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[175, 186, 152, 16, 228, 184, 182],⟨areaIndex (0,2,8),false,(176857/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[176, 187, 153, 17, 170, 182],⟨areaIndex (0,8,9),false,(158299/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[12, 187, 164, 209, 228, 19, 222],⟨areaIndex (0,4,7),true,(194783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[8, 198, 205, 3, 8],⟨areaIndex (2,3,8),false,(25067/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[153, 12, 204, 22, 232, 31, 229],⟨areaIndex (0,1,7),true,(457/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[154, 197, 14, 5, 12, 181],⟨areaIndex (1,3,8),false,(568681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 8, 206, 209, 11, 154],⟨areaIndex (3,4,7),false,(523209/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(523209/1000000)⟩, ⟨areaIndex (1,3,8),false,(568681/1000000)⟩, ⟨areaIndex (0,1,7),true,(457/4000)⟩,
   ⟨areaIndex (2,3,8),false,(25067/50000)⟩, ⟨areaIndex (0,4,7),true,(194783/1000000)⟩, ⟨areaIndex (0,8,9),false,(158299/250000)⟩,
   ⟨areaIndex (0,2,8),false,(176857/250000)⟩, ⟨areaIndex (2,3,8),true,(52127/250000)⟩, ⟨areaIndex (2,8,9),true,(177137/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(126677/1000000)⟩, ⟨areaIndex (1,2,7),true,(24997/200000)⟩, ⟨areaIndex (3,7,9),true,(15143/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[0, 195, 198, 202, 221, 21],⟨areaIndex (1,4,8),true,(147827/1000000)⟩⟩, .regular ⟨.polynomial 26,[230, 227, 12],⟨areaIndex (0,3,9),true,(38393/125000)⟩⟩,
   .regular ⟨.polynomial 0,[190, 6, 228],⟨areaIndex (4,7,9),false,(296177/500000)⟩⟩, .regular ⟨.polynomial 27,[13, 24, 213],⟨areaIndex (1,2,4),true,(355651/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[14, 218, 209],⟨areaIndex (1,2,8),true,(62197/200000)⟩⟩, .regular ⟨.polynomial 37,[12, 214, 207],⟨areaIndex (2,3,4),true,(98627/250000)⟩⟩,
   .regular ⟨.polynomial 29,[216, 213, 15],⟨areaIndex (2,4,5),true,(312677/1000000)⟩⟩, .regular ⟨.polynomial 30,[216, 15, 200],⟨areaIndex (2,4,9),true,(363137/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[229, 222, 227, 7, 9],⟨areaIndex (1,4,7),true,(137669/1000000)⟩⟩, .regular ⟨.polynomial 32,[13, 202, 236, 204, 6],⟨areaIndex (0,4,8),true,(139539/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[231, 205, 1, 212, 10],⟨areaIndex (1,4,8),true,(36957/250000)⟩⟩, .regular ⟨.polynomial 34,[7, 237, 3, 13, 233, 15, 193],⟨areaIndex (0,2,7),true,(6477/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(6477/62500)⟩, ⟨areaIndex (1,4,8),true,(36957/250000)⟩, ⟨areaIndex (0,4,8),true,(139539/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(137669/1000000)⟩, ⟨areaIndex (2,4,9),true,(363137/1000000)⟩, ⟨areaIndex (2,4,5),true,(312677/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(98627/250000)⟩, ⟨areaIndex (1,2,8),true,(62197/200000)⟩, ⟨areaIndex (1,2,4),true,(355651/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(296177/500000)⟩, ⟨areaIndex (0,3,9),true,(38393/125000)⟩, ⟨areaIndex (1,4,8),true,(147827/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 12,[207, 188, 226, 239, 1, 238, 17],⟨areaIndex (1,4,7),true,(137721/1000000)⟩⟩, .regular ⟨.polynomial 39,[226, 227, 212, 23, 29, 232, 16],⟨areaIndex (1,5,7),true,(12743/62500)⟩⟩,
   .regular ⟨.polynomial 35,[234, 223, 213, 10, 232, 7, 26],⟨areaIndex (1,5,8),true,(268941/1000000)⟩⟩, .regular ⟨.polynomial 40,[1, 224, 229, 8, 0, 225, 202],⟨areaIndex (5,7,8),true,(94153/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 198, 209],⟨areaIndex (1,8,9),false,(653477/1000000)⟩⟩, .regular ⟨.polynomial 41,[224, 222, 1],⟨areaIndex (2,5,8),true,(280153/1000000)⟩⟩,
   .support 36 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [13, 19] ⟨areaIndex (1,2,3),true,(138109/1000000)⟩, .regular ⟨.polynomial 24,[13],⟨areaIndex (2,4,5),false,(151373/250000)⟩⟩,
   .regular ⟨.polynomial 24,[13],⟨areaIndex (2,3,4),false,(687323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[27, 226, 184, 9, 19, 233, 218],⟨areaIndex (3,7,9),true,(121151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[27, 214, 248, 185, 257, 17, 244],⟨areaIndex (1,2,7),true,(15627/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[164, 228, 237, 0, 239, 16, 219],⟨areaIndex (4,5,7),true,(3167/25000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(3167/25000)⟩, ⟨areaIndex (1,2,7),true,(15627/125000)⟩, ⟨areaIndex (3,7,9),true,(121151/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(687323/1000000)⟩, ⟨areaIndex (2,4,5),false,(151373/250000)⟩, ⟨areaIndex (1,2,3),true,(138109/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(280153/1000000)⟩, ⟨areaIndex (1,8,9),false,(653477/1000000)⟩, ⟨areaIndex (5,7,8),true,(94153/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(268941/1000000)⟩, ⟨areaIndex (1,5,7),true,(12743/62500)⟩, ⟨areaIndex (1,4,7),true,(137721/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[208, 226, 13, 242, 246, 236, 16],⟨areaIndex (2,8,9),true,(7091/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[208, 224, 10, 243, 6, 238],⟨areaIndex (2,3,8),true,(208519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[208, 219, 185, 15, 261, 217, 215],⟨areaIndex (0,2,8),false,(707417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[209, 220, 186, 16, 203, 215],⟨areaIndex (0,8,9),false,(633157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[11, 220, 197, 242, 261, 18, 255],⟨areaIndex (0,4,7),true,(194791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[8, 231, 238, 3, 8],⟨areaIndex (2,3,8),false,(501323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[186, 229, 12, 4, 11, 213],⟨areaIndex (1,3,8),false,(568639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 7, 238, 241, 10, 186],⟨areaIndex (3,4,7),false,(261593/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[0, 227, 230, 234, 253, 19],⟨areaIndex (1,4,8),true,(36961/250000)⟩⟩, .regular ⟨.polynomial 43,[247, 17],⟨areaIndex (1,3,5),true,(694003/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[263, 260, 12],⟨areaIndex (0,3,9),true,(307151/1000000)⟩⟩, .regular ⟨.polynomial 27,[12, 22, 245],⟨areaIndex (1,2,4),true,(355737/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(355737/1000000)⟩, ⟨areaIndex (0,3,9),true,(307151/1000000)⟩, ⟨areaIndex (1,3,5),true,(694003/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(36961/250000)⟩, ⟨areaIndex (3,4,7),false,(261593/500000)⟩, ⟨areaIndex (1,3,8),false,(568639/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(501323/1000000)⟩, ⟨areaIndex (0,4,7),true,(194791/1000000)⟩, ⟨areaIndex (0,8,9),false,(633157/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(707417/1000000)⟩, ⟨areaIndex (2,3,8),true,(208519/1000000)⟩, ⟨areaIndex (2,8,9),true,(7091/40000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 28,[13, 250, 241],⟨areaIndex (1,2,8),true,(38877/125000)⟩⟩, .regular ⟨.polynomial 37,[11, 246, 239],⟨areaIndex (2,3,4),true,(394519/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[248, 245, 14],⟨areaIndex (2,4,5),true,(7817/25000)⟩⟩, .regular ⟨.polynomial 30,[248, 14, 232],⟨areaIndex (2,4,9),true,(14531/40000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 266, 0, 42, 262, 11, 222],⟨areaIndex (0,2,7),true,(103659/1000000)⟩⟩, .regular ⟨.polynomial 12,[236, 217, 255, 268, 8, 267, 13],⟨areaIndex (1,4,7),true,(137731/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[255, 256, 241, 19, 24, 261, 12],⟨areaIndex (1,5,7),true,(40781/200000)⟩⟩, .regular ⟨.polynomial 35,[9, 252, 242, 7, 261, 4, 22],⟨areaIndex (1,5,8),true,(268961/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[1, 253, 258, 5, 0, 254, 231],⟨areaIndex (5,7,8),true,(47079/500000)⟩⟩, .regular ⟨.polynomial 41,[252, 250, 0],⟨areaIndex (2,5,8),true,(140079/500000)⟩⟩,
   .support 36 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [9, 15] ⟨areaIndex (1,2,3),true,(17267/125000)⟩, .regular ⟨.polynomial 24,[9],⟨areaIndex (2,4,5),false,(605481/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(605481/1000000)⟩, ⟨areaIndex (1,2,3),true,(17267/125000)⟩, ⟨areaIndex (2,5,8),true,(140079/500000)⟩,
   ⟨areaIndex (5,7,8),true,(47079/500000)⟩, ⟨areaIndex (1,5,8),true,(268961/1000000)⟩, ⟨areaIndex (1,5,7),true,(40781/200000)⟩,
   ⟨areaIndex (1,4,7),true,(137731/1000000)⟩, ⟨areaIndex (0,2,7),true,(103659/1000000)⟩, ⟨areaIndex (2,4,9),true,(14531/40000)⟩,
   ⟨areaIndex (2,4,5),true,(7817/25000)⟩, ⟨areaIndex (2,3,4),true,(394519/1000000)⟩, ⟨areaIndex (1,2,8),true,(38877/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 24,[9],⟨areaIndex (2,3,4),false,(17183/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[22, 254, 212, 8, 14, 261, 246],⟨areaIndex (3,7,9),true,(121153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[22, 242, 276, 213, 285, 13, 272],⟨areaIndex (1,2,7),true,(62511/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[234, 250, 7, 269, 4, 264],⟨areaIndex (2,3,8),true,(104261/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[234, 245, 211, 19, 228, 240],⟨areaIndex (0,8,9),false,(633141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[4, 255, 262, 1, 4],⟨areaIndex (2,3,8),false,(12533/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[6, 30, 261, 264, 5, 209],⟨areaIndex (3,4,7),false,(523181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[0, 250, 253, 257, 276, 13],⟨areaIndex (1,4,8),true,(147847/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[270, 11],⟨areaIndex (1,3,5),true,(86751/125000)⟩⟩, .regular ⟨.polynomial 26,[286, 283, 7],⟨areaIndex (0,3,9),true,(307153/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 16, 268],⟨areaIndex (1,2,4),true,(355753/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 273, 264],⟨areaIndex (1,2,8),true,(155511/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(155511/500000)⟩, ⟨areaIndex (1,2,4),true,(355753/1000000)⟩, ⟨areaIndex (0,3,9),true,(307153/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(86751/125000)⟩, ⟨areaIndex (1,4,8),true,(147847/1000000)⟩, ⟨areaIndex (3,4,7),false,(523181/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(12533/25000)⟩, ⟨areaIndex (0,8,9),false,(633141/1000000)⟩, ⟨areaIndex (2,3,8),true,(104261/500000)⟩,
   ⟨areaIndex (1,2,7),true,(62511/500000)⟩, ⟨areaIndex (3,7,9),true,(121153/1000000)⟩, ⟨areaIndex (2,3,4),false,(17183/25000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 37,[8, 269, 262],⟨areaIndex (2,3,4),true,(197261/500000)⟩⟩, .regular ⟨.polynomial 12,[256, 237, 275, 288, 5, 287, 8],⟨areaIndex (1,4,7),true,(27547/200000)⟩⟩,
   .regular ⟨.polynomial 39,[275, 276, 261, 11, 16, 281, 8],⟨areaIndex (1,5,7),true,(203909/1000000)⟩⟩, .regular ⟨.polynomial 35,[6, 272, 262, 4, 281, 24, 14],⟨areaIndex (1,5,8),true,(53793/200000)⟩⟩,
   .regular ⟨.polynomial 40,[1, 273, 278, 25, 0, 274, 251],⟨areaIndex (5,7,8),true,(94159/1000000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(302739/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[13, 258, 292, 229, 301, 6, 288],⟨areaIndex (1,2,7),true,(3907/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[249, 260, 226, 11, 243, 255],⟨areaIndex (0,8,9),false,(316569/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[2, 44, 275, 278, 19, 223],⟨areaIndex (3,4,7),false,(26159/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[0, 264, 267, 271, 290, 7],⟨areaIndex (1,4,8),true,(18481/125000)⟩⟩,
   .regular ⟨.polynomial 43,[284, 5],⟨areaIndex (1,3,5),true,(694009/1000000)⟩⟩, .regular ⟨.polynomial 12,[266, 247, 285, 298, 1, 297, 3],⟨areaIndex (1,4,7),true,(17217/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(17217/125000)⟩, ⟨areaIndex (1,3,5),true,(694009/1000000)⟩, ⟨areaIndex (1,4,8),true,(18481/125000)⟩,
   ⟨areaIndex (3,4,7),false,(26159/50000)⟩, ⟨areaIndex (0,8,9),false,(316569/500000)⟩, ⟨areaIndex (1,2,7),true,(3907/31250)⟩,
   ⟨areaIndex (2,4,5),false,(302739/500000)⟩, ⟨areaIndex (5,7,8),true,(94159/1000000)⟩, ⟨areaIndex (1,5,8),true,(53793/200000)⟩,
   ⟨areaIndex (1,5,7),true,(203909/1000000)⟩, ⟨areaIndex (1,4,7),true,(27547/200000)⟩, ⟨areaIndex (2,3,4),true,(197261/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 44,[5, 0, 282],⟨areaIndex (1,2,4),true,(4447/12500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(4447/12500)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(307153/1000000)⟩, ⟨areaIndex (1,2,4),true,(4447/12500)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,3,5),true,(694009/1000000)⟩, ⟨areaIndex (1,4,8),true,(18481/125000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state21.contains) = true := by decide +kernel
  intro e he
  exact hb22 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpmpStage1
