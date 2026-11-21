module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmpppmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpppmmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((1874/15625),(833157/1000000)), ((105669/1000000),(146879/250000)), ((503101/1000000),(440531/500000)), ((415953/1000000),(112729/125000)), ((503101/1000000),(440531/500000)), ((415953/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105669/1000000),(278681/500000)), ((25799/200000),(362041/500000)), ((135083/500000),(197019/250000)), ((508953/1000000),(907/1000)), ((168071/250000),(1)), ((1874/15625),(657189/1000000))]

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
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false,
   Bracket.fact (1,4,7) true, Bracket.fact (1,4,8) false, Bracket.fact (0,2,8) true,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false, Bracket.fact (4,8,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422428165027/500000000000)⟩, ⟨areaIndex (3,4,5),false,(584047/1000000)⟩, ⟨areaIndex (2,4,5),false,(440531/500000)⟩,
   ⟨areaIndex (2,3,5),false,(118826447629/125000000000)⟩, ⟨areaIndex (1,4,5),false,(440531/500000)⟩, ⟨areaIndex (1,2,4),false,(775393/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(13751/15625)⟩, ⟨areaIndex (0,3,9),false,(97737/125000)⟩, ⟨areaIndex (0,2,4),false,(440531/500000)⟩,
   ⟨areaIndex (0,2,3),false,(17873278657/20000000000)⟩, ⟨areaIndex (0,1,4),false,(416042952361/500000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(415953/1000000)⟩, ⟨areaIndex (2,3,4),true,(59469/500000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,5),true,(415953/1000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (422428165027/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (584047/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (440531/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (118826447629/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (440531/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (775393/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (13751/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (97737/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (440531/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (17873278657/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (416042952361/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (415953/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (59469/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (415953/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 4 0 3 5 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 4 1 3 5 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 5 0 3 4 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 5 1 3 4 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 5 1 2 4 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 5 2 4 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 7 0 2 4 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 3 8 0 4 5 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 3 9 0 2 4 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 4 8 2 3 5 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 8 0 2 4 5

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,1,3,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,2,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,2,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,3,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,2,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,3,4,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,4,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,5,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (3,4,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def terms29 : SignedPoly := [((1),[(3,4,7),(3,4,5)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(3,5,7)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 7) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(4,7,8)]), ((-1),[(5,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation35 : Relation := .fan (0,3,4) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,3,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (1,2,4) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,3,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨0,2,4,7,8⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨4,0,2,7,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨4,2,5,7,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 2 7 0 3 4 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def terms46 : SignedPoly := [((1),[(2,4,7),(3,4,7)]), ((-1023/1000),[(2,4,7)]), ((1023/1000),[(2,3,7)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation47 : Relation := .fan (0,1,8) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 7 8 2 3 4 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (0,7,8,9)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨0,3,4,5,7⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def terms52 : SignedPoly := [((-1),[(0,1,8),(0,8,9)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,9)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation53 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨5,0,3,4,7⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (4,7,8,9)

def clause55 : Clause := [(relation55.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   clause46_holds S hs,
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   clause52_holds S hs,
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 17, 15],⟨areaIndex (4,5,8),false,(398047/1000000)⟩⟩, .regular ⟨.polynomial 1,[55, 24, 50, 37, 9],⟨areaIndex (1,2,5),true,(6419/62500)⟩⟩,
   .regular ⟨.polynomial 2,[56, 22, 52, 37, 7],⟨areaIndex (0,2,9),true,(11799/125000)⟩⟩, .regular ⟨.polynomial 3,[53, 22, 52, 25, 5],⟨areaIndex (0,2,7),true,(6419/62500)⟩⟩,
   .regular ⟨.polynomial 4,[2, 24, 39, 27, 9],⟨areaIndex (2,5,9),true,(23889/250000)⟩⟩, .regular ⟨.polynomial 5,[31, 24, 30, 27, 7],⟨areaIndex (2,3,7),true,(144271/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[59, 27, 56, 36, 11],⟨areaIndex (0,4,8),true,(1167/10000)⟩⟩, .regular ⟨.polynomial 7,[39, 28, 37, 30, 12],⟨areaIndex (4,5,8),true,(1167/10000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 24, 51, 32, 15],⟨areaIndex (2,4,9),true,(23443/250000)⟩⟩, .regular ⟨.polynomial 9,[56, 31, 51, 35, 55, 32, 17],⟨areaIndex (3,5,7),true,(57629/500000)⟩⟩,
   .regular ⟨.polynomial 10,[43, 31, 25, 46, 38, 36, 12],⟨areaIndex (1,3,8),true,(55509/500000)⟩⟩, .regular ⟨.polynomial 11,[59, 30, 29, 60, 57, 34, 14],⟨areaIndex (0,4,7),true,(24497/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(24497/200000)⟩, ⟨areaIndex (1,3,8),true,(55509/500000)⟩, ⟨areaIndex (3,5,7),true,(57629/500000)⟩,
   ⟨areaIndex (2,4,9),true,(23443/250000)⟩, ⟨areaIndex (4,5,8),true,(1167/10000)⟩, ⟨areaIndex (0,4,8),true,(1167/10000)⟩,
   ⟨areaIndex (2,3,7),true,(144271/1000000)⟩, ⟨areaIndex (2,5,9),true,(23889/250000)⟩, ⟨areaIndex (0,2,7),true,(6419/62500)⟩,
   ⟨areaIndex (0,2,9),true,(11799/125000)⟩, ⟨areaIndex (1,2,5),true,(6419/62500)⟩, ⟨areaIndex (4,5,8),false,(398047/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[46, 31, 30, 10, 43, 37, 14],⟨areaIndex (1,3,7),true,(105877/1000000)⟩⟩, .regular ⟨.polynomial 13,[49, 28, 34, 46, 43, 38, 14],⟨areaIndex (1,2,8),true,(176893/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[36, 29, 26, 39, 35, 4, 15],⟨areaIndex (2,7,8),true,(32253/250000)⟩⟩, .regular ⟨.polynomial 15,[38, 61, 59, 9, 64, 33, 23],⟨areaIndex (3,5,7),true,(29483/250000)⟩⟩,
   .regular ⟨.polynomial 16,[60, 29, 56, 33, 59, 31, 16],⟨areaIndex (0,3,8),true,(24217/250000)⟩⟩, .regular ⟨.polynomial 17,[39, 62, 5, 41, 13, 33, 25],⟨areaIndex (3,7,9),true,(56059/500000)⟩⟩,
   .regular ⟨.polynomial 18,[43, 30, 2, 39, 37, 35, 17],⟨areaIndex (2,3,7),true,(29293/200000)⟩⟩, .regular ⟨.polynomial 19,[42, 58, 63, 4, 68, 31, 27],⟨areaIndex (5,7,8),true,(96689/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[71, 66, 7],⟨areaIndex (0,1,3),true,(291877/1000000)⟩⟩, .regular ⟨.polynomial 21,[29, 14, 42],⟨areaIndex (0,2,8),false,(335681/500000)⟩⟩,
   .regular ⟨.polynomial 22,[18, 61, 7],⟨areaIndex (0,2,8),true,(81179/250000)⟩⟩, .regular ⟨.polynomial 23,[69, 61, 5],⟨areaIndex (0,3,9),true,(149059/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(149059/500000)⟩, ⟨areaIndex (0,2,8),true,(81179/250000)⟩, ⟨areaIndex (0,2,8),false,(335681/500000)⟩,
   ⟨areaIndex (0,1,3),true,(291877/1000000)⟩, ⟨areaIndex (5,7,8),true,(96689/1000000)⟩, ⟨areaIndex (2,3,7),true,(29293/200000)⟩,
   ⟨areaIndex (3,7,9),true,(56059/500000)⟩, ⟨areaIndex (0,3,8),true,(24217/250000)⟩, ⟨areaIndex (3,5,7),true,(29483/250000)⟩,
   ⟨areaIndex (2,7,8),true,(32253/250000)⟩, ⟨areaIndex (1,2,8),true,(176893/1000000)⟩, ⟨areaIndex (1,3,7),true,(105877/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[10, 54, 45],⟨areaIndex (1,2,4),true,(362893/1000000)⟩⟩, .regular ⟨.polynomial 25,[14, 55, 42],⟨areaIndex (1,3,4),true,(148509/500000)⟩⟩,
   .regular ⟨.polynomial 26,[47, 11, 38],⟨areaIndex (2,4,7),true,(78753/250000)⟩⟩, .regular ⟨.polynomial 27,[46, 12, 7],⟨areaIndex (2,5,8),true,(318701/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[45, 43, 20],⟨areaIndex (3,4,5),true,(3027/10000)⟩⟩, .support 29 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [47, 30] ⟨areaIndex (3,5,7),true,(59857/500000)⟩,
   .regular ⟨.polynomial 30,[1],⟨areaIndex (2,3,5),false,(6973/10000)⟩⟩, .regular ⟨.polynomial 31,[54],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[41, 13, 78, 28, 73, 4, 47],⟨areaIndex (5,7,8),true,(116487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[41, 6, 21, 29, 9, 57, 49],⟨areaIndex (3,7,9),true,(166337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[42, 55, 27, 11, 10, 58, 50],⟨areaIndex (3,8,9),true,(114651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[13, 20, 74, 31, 79, 58, 27],⟨areaIndex (4,5,7),true,(89939/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(89939/500000)⟩, ⟨areaIndex (3,8,9),true,(114651/1000000)⟩, ⟨areaIndex (3,7,9),true,(166337/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(116487/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(6973/10000)⟩,
   ⟨areaIndex (3,5,7),true,(59857/500000)⟩, ⟨areaIndex (3,4,5),true,(3027/10000)⟩, ⟨areaIndex (2,5,8),true,(318701/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(78753/250000)⟩, ⟨areaIndex (1,3,4),true,(148509/500000)⟩, ⟨areaIndex (1,2,4),true,(362893/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[42, 47, 73, 29, 90, 11, 71],⟨areaIndex (1,2,8),true,(89281/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,2, true⟩,[42, 58, 67, 0, 91, 45],⟨areaIndex (0,2,8),false,(2058/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[42, 2, 67, 69, 73, 29, 33],⟨areaIndex (2,7,9),true,(93351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 9, 58, 20, 93, 18, 91],⟨areaIndex (0,1,7),true,(29881/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[9, 10, 59, 21, 66, 42],⟨areaIndex (2,4,7),false,(149107/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[10, 11, 60, 22, 9, 42],⟨areaIndex (3,4,7),false,(458417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[44, 6, 61, 15, 92, 91],⟨areaIndex (0,2,7),true,(21301/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[2, 55, 28, 64, 93, 31],⟨areaIndex (0,4,8),true,(127313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[3, 56, 29, 65, 67, 8],⟨areaIndex (4,5,8),true,(68131/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[46, 0, 60, 62, 91, 33, 87],⟨areaIndex (0,7,8),true,(19539/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[47, 1, 61, 63, 20, 79],⟨areaIndex (1,3,8),true,(113529/1000000)⟩⟩, .regular ⟨.polynomial 32,[1, 59],⟨areaIndex (0,2,4),true,(139509/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(139509/200000)⟩, ⟨areaIndex (1,3,8),true,(113529/1000000)⟩, ⟨areaIndex (0,7,8),true,(19539/200000)⟩,
   ⟨areaIndex (4,5,8),true,(68131/500000)⟩, ⟨areaIndex (0,4,8),true,(127313/1000000)⟩, ⟨areaIndex (0,2,7),true,(21301/200000)⟩,
   ⟨areaIndex (3,4,7),false,(458417/1000000)⟩, ⟨areaIndex (2,4,7),false,(149107/250000)⟩, ⟨areaIndex (0,1,7),true,(29881/250000)⟩,
   ⟨areaIndex (2,7,9),true,(93351/1000000)⟩, ⟨areaIndex (0,2,8),false,(2058/3125)⟩, ⟨areaIndex (1,2,8),true,(89281/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 33,[2, 60],⟨areaIndex (0,4,9),true,(139509/200000)⟩⟩, .regular ⟨.polynomial 34,[61, 16],⟨areaIndex (2,4,5),true,(716337/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[33, 6, 67],⟨areaIndex (0,3,4),true,(317181/1000000)⟩⟩, .regular ⟨.polynomial 36,[97, 89, 17],⟨areaIndex (0,3,9),true,(352337/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[15, 82, 73],⟨areaIndex (1,2,4),true,(182281/500000)⟩⟩, .regular ⟨.polynomial 38,[6, 83, 70],⟨areaIndex (1,3,4),true,(299529/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[71, 69, 9],⟨areaIndex (3,4,5),true,(161131/500000)⟩⟩, .regular ⟨.polynomial 39,[7, 9, 12, 11, 17],⟨areaIndex (0,4,7),true,(124067/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[110, 6, 105, 3, 64],⟨areaIndex (1,2,5),true,(114093/1000000)⟩⟩, .regular ⟨.polynomial 2,[111, 48, 9, 92, 62],⟨areaIndex (0,2,9),true,(94909/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[66, 27, 107, 84, 8],⟨areaIndex (0,2,3),false,(421103/500000)⟩⟩, .regular ⟨.polynomial 3,[11, 78, 108, 32, 61],⟨areaIndex (0,2,7),true,(106879/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(106879/1000000)⟩, ⟨areaIndex (0,2,3),false,(421103/500000)⟩, ⟨areaIndex (0,2,9),true,(94909/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(114093/1000000)⟩, ⟨areaIndex (0,4,7),true,(124067/1000000)⟩, ⟨areaIndex (3,4,5),true,(161131/500000)⟩,
   ⟨areaIndex (1,3,4),true,(299529/1000000)⟩, ⟨areaIndex (1,2,4),true,(182281/500000)⟩, ⟨areaIndex (0,3,9),true,(352337/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(317181/1000000)⟩, ⟨areaIndex (2,4,5),true,(716337/1000000)⟩, ⟨areaIndex (0,4,9),true,(139509/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 4,[3, 51, 95, 10, 65],⟨areaIndex (2,5,9),true,(49857/500000)⟩⟩, .regular ⟨.polynomial 41,[87, 0, 85, 11, 30],⟨areaIndex (2,4,9),true,(112547/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 74, 6, 83, 21],⟨areaIndex (0,4,8),true,(8007/62500)⟩⟩, .regular ⟨.polynomial 43,[13, 79, 1, 8, 63],⟨areaIndex (2,3,4),true,(60891/500000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 76, 85, 28, 23],⟨areaIndex (4,5,8),true,(27949/200000)⟩⟩, .regular ⟨.polynomial 9,[112, 38, 107, 1, 111, 15, 73],⟨areaIndex (3,5,7),true,(60859/500000)⟩⟩,
   .regular ⟨.polynomial 11,[15, 85, 84, 115, 112, 16, 35],⟨areaIndex (0,4,7),true,(43763/250000)⟩⟩, .regular ⟨.polynomial 12,[13, 86, 85, 10, 98, 92, 69],⟨areaIndex (1,3,7),true,(111651/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[17, 29, 84, 8, 16, 41, 74],⟨areaIndex (2,3,7),true,(85527/500000)⟩⟩, .regular ⟨.polynomial 13,[16, 84, 90, 102, 99, 94, 70],⟨areaIndex (1,2,8),true,(95259/500000)⟩⟩,
   .regular ⟨.polynomial 14,[43, 85, 82, 95, 91, 4, 71],⟨areaIndex (2,7,8),true,(5431/40000)⟩⟩, .regular ⟨.polynomial 15,[21, 117, 115, 2, 120, 89, 79],⟨areaIndex (3,5,7),true,(123117/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(123117/1000000)⟩, ⟨areaIndex (2,7,8),true,(5431/40000)⟩, ⟨areaIndex (1,2,8),true,(95259/500000)⟩,
   ⟨areaIndex (2,3,7),true,(85527/500000)⟩, ⟨areaIndex (1,3,7),true,(111651/1000000)⟩, ⟨areaIndex (0,4,7),true,(43763/250000)⟩,
   ⟨areaIndex (3,5,7),true,(60859/500000)⟩, ⟨areaIndex (4,5,8),true,(27949/200000)⟩, ⟨areaIndex (2,3,4),true,(60891/500000)⟩,
   ⟨areaIndex (0,4,8),true,(8007/62500)⟩, ⟨areaIndex (2,4,9),true,(112547/1000000)⟩, ⟨areaIndex (2,5,9),true,(49857/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 16,[116, 37, 112, 89, 23, 87, 72],⟨areaIndex (0,3,8),true,(49821/500000)⟩⟩, .regular ⟨.polynomial 20,[33, 119, 5],⟨areaIndex (0,1,3),true,(12967/40000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 28, 3],⟨areaIndex (0,2,8),true,(340349/1000000)⟩⟩, .regular ⟨.polynomial 24,[5, 105, 96],⟨areaIndex (1,2,4),true,(188259/500000)⟩⟩,
   .regular ⟨.polynomial 26,[97, 5, 88],⟨areaIndex (2,4,7),true,(12871/40000)⟩⟩, .regular ⟨.polynomial 27,[96, 6, 44],⟨areaIndex (2,5,8),true,(172631/500000)⟩⟩,
   .regular ⟨.polynomial 28,[95, 93, 13],⟨areaIndex (3,4,5),true,(65149/200000)⟩⟩, .support 46 ⟨areaIndex (2,4,7), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [2, 37] ⟨areaIndex (2,3,7),true,(11099/62500)⟩,
   .regular ⟨.polynomial 30,[1],⟨areaIndex (2,3,5),false,(134851/200000)⟩⟩, .regular ⟨.polynomial 31,[17],⟨areaIndex (2,4,5),false,(439109/500000)⟩⟩,
   .regular ⟨.polynomial 31,[32],⟨areaIndex (2,3,4),false,(283663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[93, 114, 16, 43, 25, 118, 21],⟨areaIndex (2,7,9),true,(96021/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(96021/1000000)⟩, ⟨areaIndex (2,3,4),false,(283663/1000000)⟩, ⟨areaIndex (2,4,5),false,(439109/500000)⟩,
   ⟨areaIndex (2,3,5),false,(134851/200000)⟩, ⟨areaIndex (2,3,7),true,(11099/62500)⟩, ⟨areaIndex (3,4,5),true,(65149/200000)⟩,
   ⟨areaIndex (2,5,8),true,(172631/500000)⟩, ⟨areaIndex (2,4,7),true,(12871/40000)⟩, ⟨areaIndex (1,2,4),true,(188259/500000)⟩,
   ⟨areaIndex (0,2,8),true,(340349/1000000)⟩, ⟨areaIndex (0,1,3),true,(12967/40000)⟩, ⟨areaIndex (0,3,8),true,(49821/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[25, 4, 130, 24, 125, 6, 99],⟨areaIndex (5,7,8),true,(24171/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[93, 8, 18, 25, 33, 109, 101],⟨areaIndex (3,7,9),true,(187713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[94, 107, 23, 11, 34, 110, 102],⟨areaIndex (3,8,9),true,(60187/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[49, 16, 41, 27, 131, 37, 22],⟨areaIndex (4,5,7),true,(6033/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[7, 16, 107, 8, 142, 14, 140],⟨areaIndex (0,1,7),true,(24977/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[8, 17, 108, 9, 25, 7],⟨areaIndex (2,4,7),false,(72491/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[0, 102, 19, 111, 42, 23],⟨areaIndex (0,4,8),true,(139933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[1, 103, 20, 112, 41, 3],⟨areaIndex (4,5,8),true,(72917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[93, 0, 107, 109, 138, 25, 134],⟨areaIndex (0,7,8),true,(21213/200000)⟩⟩, .regular ⟨.polynomial 32,[0, 105],⟨areaIndex (0,2,4),true,(141183/200000)⟩⟩,
   .regular ⟨.polynomial 33,[1, 106],⟨areaIndex (0,4,9),true,(141183/200000)⟩⟩, .regular ⟨.polynomial 34,[107, 10],⟨areaIndex (2,4,5),true,(144141/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(144141/200000)⟩, ⟨areaIndex (0,4,9),true,(141183/200000)⟩, ⟨areaIndex (0,2,4),true,(141183/200000)⟩,
   ⟨areaIndex (0,7,8),true,(21213/200000)⟩, ⟨areaIndex (4,5,8),true,(72917/500000)⟩, ⟨areaIndex (0,4,8),true,(139933/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(72491/125000)⟩, ⟨areaIndex (0,1,7),true,(24977/200000)⟩, ⟨areaIndex (4,5,7),true,(6033/31250)⟩,
   ⟨areaIndex (3,8,9),true,(60187/500000)⟩, ⟨areaIndex (3,7,9),true,(187713/1000000)⟩, ⟨areaIndex (5,7,8),true,(24171/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 47,[7, 3, 123],⟨areaIndex (0,1,8),true,(6479/20000)⟩⟩, .regular ⟨.polynomial 35,[24, 6, 114],⟨areaIndex (0,3,4),true,(13303/40000)⟩⟩,
   .regular ⟨.polynomial 36,[144, 136, 12],⟨areaIndex (0,3,9),true,(373713/1000000)⟩⟩, .regular ⟨.polynomial 0,[116, 114, 7],⟨areaIndex (3,4,5),true,(165917/500000)⟩⟩,
   .regular ⟨.polynomial 1,[154, 4, 149, 24, 108],⟨areaIndex (1,2,5),true,(14477/125000)⟩⟩, .regular ⟨.polynomial 2,[155, 39, 7, 136, 106],⟨areaIndex (0,2,9),true,(19633/200000)⟩⟩,
   .regular ⟨.polynomial 40,[110, 21, 151, 38, 6],⟨areaIndex (0,2,3),false,(808563/1000000)⟩⟩, .regular ⟨.polynomial 3,[9, 122, 152, 26, 21],⟨areaIndex (0,2,7),true,(27207/250000)⟩⟩,
   .regular ⟨.polynomial 4,[3, 42, 139, 8, 109],⟨areaIndex (2,5,9),true,(103251/1000000)⟩⟩, .regular ⟨.polynomial 41,[41, 0, 129, 9, 24],⟨areaIndex (2,4,9),true,(23611/200000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 118, 39, 127, 16],⟨areaIndex (0,4,8),true,(35319/250000)⟩⟩, .regular ⟨.polynomial 48,[0, 1, 12, 128, 115],⟨areaIndex (4,8,9),true,(46721/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(46721/500000)⟩, ⟨areaIndex (0,4,8),true,(35319/250000)⟩, ⟨areaIndex (2,4,9),true,(23611/200000)⟩,
   ⟨areaIndex (2,5,9),true,(103251/1000000)⟩, ⟨areaIndex (0,2,7),true,(27207/250000)⟩, ⟨areaIndex (0,2,3),false,(808563/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(19633/200000)⟩, ⟨areaIndex (1,2,5),true,(14477/125000)⟩, ⟨areaIndex (3,4,5),true,(165917/500000)⟩,
   ⟨areaIndex (0,3,9),true,(373713/1000000)⟩, ⟨areaIndex (0,3,4),true,(13303/40000)⟩, ⟨areaIndex (0,1,8),true,(6479/20000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 43,[12, 124, 2, 8, 108],⟨areaIndex (2,3,4),true,(62851/500000)⟩⟩, .regular ⟨.polynomial 44,[13, 121, 130, 21, 19],⟨areaIndex (4,5,8),true,(29307/200000)⟩⟩,
   .regular ⟨.polynomial 9,[157, 33, 152, 1, 156, 14, 118],⟨areaIndex (3,5,7),true,(61653/500000)⟩⟩, .regular ⟨.polynomial 11,[13, 130, 129, 160, 157, 15, 30],⟨areaIndex (0,4,7),true,(183761/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 28, 128, 8, 13, 35, 118],⟨areaIndex (2,3,7),true,(92213/500000)⟩⟩, .regular ⟨.polynomial 13,[37, 128, 134, 146, 143, 138, 114],⟨areaIndex (1,2,8),true,(192421/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[37, 129, 126, 139, 135, 3, 115],⟨areaIndex (2,7,8),true,(27421/200000)⟩⟩, .regular ⟨.polynomial 15,[19, 161, 159, 2, 164, 133, 123],⟨areaIndex (3,5,7),true,(12499/100000)⟩⟩,
   .regular ⟨.polynomial 16,[160, 29, 156, 133, 21, 131, 116],⟨areaIndex (0,3,8),true,(101193/1000000)⟩⟩, .regular ⟨.polynomial 49,[133, 2, 11, 131, 141, 129, 34],⟨areaIndex (7,8,9),true,(22829/200000)⟩⟩,
   .regular ⟨.polynomial 21,[126, 11, 139],⟨areaIndex (0,2,8),false,(323393/500000)⟩⟩, .regular ⟨.polynomial 22,[15, 26, 4],⟨areaIndex (0,2,8),true,(175999/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(175999/500000)⟩, ⟨areaIndex (0,2,8),false,(323393/500000)⟩, ⟨areaIndex (7,8,9),true,(22829/200000)⟩,
   ⟨areaIndex (0,3,8),true,(101193/1000000)⟩, ⟨areaIndex (3,5,7),true,(12499/100000)⟩, ⟨areaIndex (2,7,8),true,(27421/200000)⟩,
   ⟨areaIndex (1,2,8),true,(192421/1000000)⟩, ⟨areaIndex (2,3,7),true,(92213/500000)⟩, ⟨areaIndex (0,4,7),true,(183761/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(61653/500000)⟩, ⟨areaIndex (4,5,8),true,(29307/200000)⟩, ⟨areaIndex (2,3,4),true,(62851/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 50,[27, 158, 2],⟨areaIndex (0,8,9),true,(31321/100000)⟩⟩, .regular ⟨.polynomial 24,[7, 151, 142],⟨areaIndex (1,2,4),true,(378421/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[143, 7, 134],⟨areaIndex (2,4,7),true,(64621/200000)⟩⟩, .regular ⟨.polynomial 27,[142, 8, 38],⟨areaIndex (2,5,8),true,(4387/12500)⟩⟩,
   .regular ⟨.polynomial 28,[141, 139, 14],⟨areaIndex (3,4,5),true,(66507/200000)⟩⟩, .regular ⟨.polynomial 30,[0],⟨areaIndex (2,3,5),false,(133493/200000)⟩⟩,
   .regular ⟨.polynomial 31,[17],⟨areaIndex (2,4,5),false,(437149/500000)⟩⟩, .regular ⟨.polynomial 31,[31],⟨areaIndex (2,3,4),false,(55859/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[138, 159, 16, 39, 26, 163, 22],⟨areaIndex (2,7,9),true,(97337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[26, 16, 175, 25, 170, 5, 144],⟨areaIndex (5,7,8),true,(12267/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[138, 7, 18, 26, 31, 154, 146],⟨areaIndex (3,7,9),true,(195943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[139, 152, 24, 11, 29, 137],⟨areaIndex (0,8,9),false,(630313/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(630313/1000000)⟩, ⟨areaIndex (3,7,9),true,(195943/1000000)⟩, ⟨areaIndex (5,7,8),true,(12267/100000)⟩,
   ⟨areaIndex (2,7,9),true,(97337/1000000)⟩, ⟨areaIndex (2,3,4),false,(55859/200000)⟩, ⟨areaIndex (2,4,5),false,(437149/500000)⟩,
   ⟨areaIndex (2,3,5),false,(133493/200000)⟩, ⟨areaIndex (3,4,5),true,(66507/200000)⟩, ⟨areaIndex (2,5,8),true,(4387/12500)⟩,
   ⟨areaIndex (2,4,7),true,(64621/200000)⟩, ⟨areaIndex (1,2,4),true,(378421/1000000)⟩, ⟨areaIndex (0,8,9),true,(31321/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[140, 153, 25, 12, 181, 5],⟨areaIndex (2,5,8),false,(158001/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[141, 154, 26, 13, 34, 157, 149],⟨areaIndex (3,8,9),true,(12263/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[15, 19, 41, 30, 178, 38, 24],⟨areaIndex (4,5,7),true,(204943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[141, 27, 14, 28, 189, 13, 170],⟨areaIndex (1,2,8),true,(194579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[10, 20, 155, 23, 27, 9],⟨areaIndex (2,4,7),false,(142811/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[10, 2, 156, 14, 145, 181],⟨areaIndex (0,4,7),false,(427369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[1, 150, 23, 159, 44, 26],⟨areaIndex (0,4,8),true,(144841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[2, 151, 24, 160, 43, 4],⟨areaIndex (4,5,8),true,(150697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[7, 10, 25, 159, 194, 192, 43],⟨areaIndex (0,1,7),true,(15873/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[142, 1, 156, 158, 187, 29, 183],⟨areaIndex (0,7,8),true,(26863/250000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 154],⟨areaIndex (0,2,4),true,(353651/500000)⟩⟩, .regular ⟨.polynomial 33,[1, 155],⟨areaIndex (0,4,9),true,(353651/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(353651/500000)⟩, ⟨areaIndex (0,2,4),true,(353651/500000)⟩, ⟨areaIndex (0,7,8),true,(26863/250000)⟩,
   ⟨areaIndex (0,1,7),true,(15873/125000)⟩, ⟨areaIndex (4,5,8),true,(150697/1000000)⟩, ⟨areaIndex (0,4,8),true,(144841/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(427369/1000000)⟩, ⟨areaIndex (2,4,7),false,(142811/250000)⟩, ⟨areaIndex (1,2,8),true,(194579/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(204943/1000000)⟩, ⟨areaIndex (3,8,9),true,(12263/100000)⟩, ⟨areaIndex (2,5,8),false,(158001/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 34,[156, 14],⟨areaIndex (2,4,5),true,(18063/25000)⟩⟩, .regular ⟨.polynomial 47,[4, 3, 172],⟨areaIndex (0,1,8),true,(81859/250000)⟩⟩,
   .regular ⟨.polynomial 35,[29, 7, 163],⟨areaIndex (0,3,4),true,(169517/500000)⟩⟩, .regular ⟨.polynomial 36,[193, 185, 16],⟨areaIndex (0,3,9),true,(381943/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 178, 169],⟨areaIndex (1,2,4),true,(380579/1000000)⟩⟩, .regular ⟨.polynomial 0,[166, 164, 9],⟨areaIndex (3,4,5),true,(336697/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[3, 192, 196, 194, 12],⟨areaIndex (0,3,5),true,(18803/200000)⟩⟩, .regular ⟨.polynomial 1,[205, 6, 200, 2, 159],⟨areaIndex (1,2,5),true,(29109/250000)⟩⟩,
   .regular ⟨.polynomial 2,[206, 46, 9, 187, 157],⟨areaIndex (0,2,9),true,(6187/62500)⟩⟩, .regular ⟨.polynomial 40,[161, 27, 202, 44, 8],⟨areaIndex (0,2,3),false,(797747/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[11, 173, 203, 31, 27],⟨areaIndex (0,2,7),true,(21921/200000)⟩⟩, .regular ⟨.polynomial 4,[3, 49, 190, 10, 160],⟨areaIndex (2,5,9),true,(52193/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(52193/500000)⟩, ⟨areaIndex (0,2,7),true,(21921/200000)⟩, ⟨areaIndex (0,2,3),false,(797747/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(6187/62500)⟩, ⟨areaIndex (1,2,5),true,(29109/250000)⟩, ⟨areaIndex (0,3,5),true,(18803/200000)⟩,
   ⟨areaIndex (3,4,5),true,(336697/1000000)⟩, ⟨areaIndex (1,2,4),true,(380579/1000000)⟩, ⟨areaIndex (0,3,9),true,(381943/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(169517/500000)⟩, ⟨areaIndex (0,1,8),true,(81859/250000)⟩, ⟨areaIndex (2,4,5),true,(18063/25000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 41,[47, 0, 180, 11, 30],⟨areaIndex (2,4,9),true,(120329/1000000)⟩⟩, .regular ⟨.polynomial 42,[14, 169, 45, 178, 20],⟨areaIndex (0,4,8),true,(145067/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 1, 14, 179, 166],⟨areaIndex (4,8,9),true,(94471/1000000)⟩⟩, .regular ⟨.polynomial 43,[14, 175, 2, 9, 159],⟨areaIndex (2,3,4),true,(127487/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 172, 181, 25, 23],⟨areaIndex (4,5,8),true,(150993/1000000)⟩⟩, .regular ⟨.polynomial 11,[14, 180, 179, 210, 207, 16, 35],⟨areaIndex (0,4,7),true,(186783/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 33, 178, 7, 14, 39, 168],⟨areaIndex (2,3,7),true,(94653/500000)⟩⟩, .regular ⟨.polynomial 14,[40, 178, 175, 188, 184, 47, 164],⟨areaIndex (2,7,8),true,(27517/200000)⟩⟩,
   .regular ⟨.polynomial 15,[19, 210, 208, 1, 213, 182, 172],⟨areaIndex (3,5,7),true,(1964/15625)⟩⟩, .regular ⟨.polynomial 16,[209, 31, 205, 182, 21, 180, 165],⟨areaIndex (0,3,8),true,(50797/500000)⟩⟩,
   .regular ⟨.polynomial 49,[182, 2, 9, 180, 190, 178, 38],⟨areaIndex (7,8,9),true,(116847/1000000)⟩⟩, .regular ⟨.polynomial 21,[175, 9, 188],⟨areaIndex (0,2,8),false,(128599/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(128599/200000)⟩, ⟨areaIndex (7,8,9),true,(116847/1000000)⟩, ⟨areaIndex (0,3,8),true,(50797/500000)⟩,
   ⟨areaIndex (3,5,7),true,(1964/15625)⟩, ⟨areaIndex (2,7,8),true,(27517/200000)⟩, ⟨areaIndex (2,3,7),true,(94653/500000)⟩,
   ⟨areaIndex (0,4,7),true,(186783/1000000)⟩, ⟨areaIndex (4,5,8),true,(150993/1000000)⟩, ⟨areaIndex (2,3,4),true,(127487/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(94471/1000000)⟩, ⟨areaIndex (0,4,8),true,(145067/1000000)⟩, ⟨areaIndex (2,4,9),true,(120329/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 22,[13, 26, 4],⟨areaIndex (0,2,8),true,(177321/500000)⟩⟩, .regular ⟨.polynomial 50,[27, 207, 2],⟨areaIndex (0,8,9),true,(317299/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[191, 6, 182],⟨areaIndex (2,4,7),true,(64717/200000)⟩⟩, .regular ⟨.polynomial 27,[190, 7, 41],⟨areaIndex (2,5,8),true,(70651/200000)⟩⟩,
   .regular ⟨.polynomial 28,[189, 187, 11],⟨areaIndex (3,4,5),true,(336993/1000000)⟩⟩, .support 52 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [27, 41] ⟨areaIndex (0,1,9),true,(125689/1000000)⟩,
   .regular ⟨.polynomial 30,[1],⟨areaIndex (2,3,5),false,(663007/1000000)⟩⟩, .regular ⟨.polynomial 31,[15],⟨areaIndex (2,4,5),false,(872513/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[31],⟨areaIndex (2,3,4),false,(6937/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[187, 208, 15, 36, 24, 212, 20],⟨areaIndex (2,7,9),true,(1223/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[24, 15, 224, 23, 219, 6, 193],⟨areaIndex (5,7,8),true,(6167/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[187, 8, 17, 24, 31, 203, 195],⟨areaIndex (3,7,9),true,(199119/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(199119/1000000)⟩, ⟨areaIndex (5,7,8),true,(6167/50000)⟩, ⟨areaIndex (2,7,9),true,(1223/12500)⟩,
   ⟨areaIndex (2,3,4),false,(6937/25000)⟩, ⟨areaIndex (2,4,5),false,(872513/1000000)⟩, ⟨areaIndex (2,3,5),false,(663007/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(125689/1000000)⟩, ⟨areaIndex (3,4,5),true,(336993/1000000)⟩, ⟨areaIndex (2,5,8),true,(70651/200000)⟩,
   ⟨areaIndex (2,4,7),true,(64717/200000)⟩, ⟨areaIndex (0,8,9),true,(317299/1000000)⟩, ⟨areaIndex (0,2,8),true,(177321/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[188, 201, 22, 11, 27, 186],⟨areaIndex (0,8,9),false,(39123/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[189, 202, 23, 12, 230, 5],⟨areaIndex (2,5,8),false,(31347/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[190, 203, 24, 13, 34, 206, 198],⟨areaIndex (3,8,9),true,(123499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[15, 19, 41, 28, 227, 38, 22],⟨areaIndex (4,5,7),true,(41617/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[190, 25, 14, 26, 238, 35, 219],⟨areaIndex (1,2,8),true,(196683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[10, 20, 204, 22, 25, 9],⟨areaIndex (2,4,7),false,(141707/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[11, 21, 205, 23, 9, 187],⟨areaIndex (3,4,7),false,(444003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[11, 3, 206, 16, 195, 231],⟨areaIndex (0,4,7),false,(85181/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[2, 200, 24, 209, 45, 26],⟨areaIndex (0,4,8),true,(146693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[3, 201, 25, 210, 44, 5],⟨areaIndex (4,5,8),true,(30537/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 11, 26, 209, 244, 242, 44],⟨areaIndex (0,1,7),true,(3993/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[192, 1, 206, 208, 237, 29, 233],⟨areaIndex (0,7,8),true,(107933/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(107933/1000000)⟩, ⟨areaIndex (0,1,7),true,(3993/31250)⟩, ⟨areaIndex (4,5,8),true,(30537/200000)⟩,
   ⟨areaIndex (0,4,8),true,(146693/1000000)⟩, ⟨areaIndex (0,4,7),false,(85181/200000)⟩, ⟨areaIndex (3,4,7),false,(444003/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(141707/250000)⟩, ⟨areaIndex (1,2,8),true,(196683/1000000)⟩, ⟨areaIndex (4,5,7),true,(41617/200000)⟩,
   ⟨areaIndex (3,8,9),true,(123499/1000000)⟩, ⟨areaIndex (2,5,8),false,(31347/50000)⟩, ⟨areaIndex (0,8,9),false,(39123/62500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[5, 204, 206, 209, 41, 236, 234],⟨areaIndex (0,5,8),true,(23303/250000)⟩⟩, .regular ⟨.polynomial 32,[1, 205],⟨areaIndex (0,2,4),true,(707783/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 206],⟨areaIndex (0,4,9),true,(707783/1000000)⟩⟩, .regular ⟨.polynomial 34,[207, 16],⟨areaIndex (2,4,5),true,(72319/100000)⟩⟩,
   .regular ⟨.polynomial 47,[5, 4, 223],⟨areaIndex (0,1,8),true,(328709/1000000)⟩⟩, .regular ⟨.polynomial 35,[31, 8, 214],⟨areaIndex (0,3,4),true,(341287/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[244, 236, 18],⟨areaIndex (0,3,9),true,(385119/1000000)⟩⟩, .regular ⟨.polynomial 37,[14, 229, 220],⟨areaIndex (1,2,4),true,(382683/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[217, 215, 10],⟨areaIndex (3,4,5),true,(67737/200000)⟩⟩, .regular ⟨.polynomial 53,[253, 6, 27, 245, 211],⟨areaIndex (0,5,9),true,(46577/500000)⟩⟩,
   .regular ⟨.polynomial 51,[4, 244, 248, 246, 14],⟨areaIndex (0,3,5),true,(9483/100000)⟩⟩, .regular ⟨.polynomial 1,[257, 7, 252, 3, 211],⟨areaIndex (1,2,5),true,(116729/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(116729/1000000)⟩, ⟨areaIndex (0,3,5),true,(9483/100000)⟩, ⟨areaIndex (0,5,9),true,(46577/500000)⟩,
   ⟨areaIndex (3,4,5),true,(67737/200000)⟩, ⟨areaIndex (1,2,4),true,(382683/1000000)⟩, ⟨areaIndex (0,3,9),true,(385119/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(341287/1000000)⟩, ⟨areaIndex (0,1,8),true,(328709/1000000)⟩, ⟨areaIndex (2,4,5),true,(72319/100000)⟩,
   ⟨areaIndex (0,4,9),true,(707783/1000000)⟩, ⟨areaIndex (0,2,4),true,(707783/1000000)⟩, ⟨areaIndex (0,5,8),true,(23303/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 2,[258, 47, 10, 239, 209],⟨areaIndex (0,2,9),true,(99323/1000000)⟩⟩, .regular ⟨.polynomial 40,[213, 30, 254, 45, 9],⟨areaIndex (0,2,3),false,(791347/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[12, 225, 255, 35, 30],⟨areaIndex (0,2,7),true,(27483/250000)⟩⟩, .regular ⟨.polynomial 4,[3, 50, 242, 11, 212],⟨areaIndex (2,5,9),true,(104853/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[48, 0, 232, 12, 33],⟨areaIndex (2,4,9),true,(121603/1000000)⟩⟩, .regular ⟨.polynomial 42,[15, 221, 47, 230, 23],⟨areaIndex (0,4,8),true,(36693/250000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 1, 15, 231, 218],⟨areaIndex (4,8,9),true,(47483/500000)⟩⟩, .regular ⟨.polynomial 43,[15, 227, 2, 10, 211],⟨areaIndex (2,3,4),true,(25671/200000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 224, 233, 28, 26],⟨areaIndex (4,5,8),true,(30559/200000)⟩⟩, .regular ⟨.polynomial 11,[15, 232, 231, 262, 259, 17, 38],⟨areaIndex (0,4,7),true,(188449/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[16, 36, 230, 7, 15, 43, 220],⟨areaIndex (2,3,7),true,(191161/1000000)⟩⟩, .regular ⟨.polynomial 14,[44, 230, 227, 240, 236, 50, 216],⟨areaIndex (2,7,8),true,(68887/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(68887/500000)⟩, ⟨areaIndex (2,3,7),true,(191161/1000000)⟩, ⟨areaIndex (0,4,7),true,(188449/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(30559/200000)⟩, ⟨areaIndex (2,3,4),true,(25671/200000)⟩, ⟨areaIndex (4,8,9),true,(47483/500000)⟩,
   ⟨areaIndex (0,4,8),true,(36693/250000)⟩, ⟨areaIndex (2,4,9),true,(121603/1000000)⟩, ⟨areaIndex (2,5,9),true,(104853/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(27483/250000)⟩, ⟨areaIndex (0,2,3),false,(791347/1000000)⟩, ⟨areaIndex (0,2,9),true,(99323/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 15,[20, 262, 260, 1, 265, 234, 224],⟨areaIndex (3,5,7),true,(125963/1000000)⟩⟩, .regular ⟨.polynomial 16,[261, 34, 15, 234, 22, 232, 217],⟨areaIndex (0,3,8),true,(101759/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[234, 2, 9, 232, 242, 230, 41],⟨areaIndex (7,8,9),true,(59051/500000)⟩⟩, .regular ⟨.polynomial 21,[227, 9, 240],⟨areaIndex (0,2,8),false,(64129/100000)⟩⟩,
   .regular ⟨.polynomial 22,[13, 28, 4],⟨areaIndex (0,2,8),true,(355639/1000000)⟩⟩, .regular ⟨.polynomial 50,[29, 259, 2],⟨areaIndex (0,8,9),true,(63807/200000)⟩⟩,
   .regular ⟨.polynomial 26,[243, 6, 234],⟨areaIndex (2,4,7),true,(161887/500000)⟩⟩, .regular ⟨.polynomial 27,[242, 7, 44],⟨areaIndex (2,5,8),true,(177057/500000)⟩⟩,
   .regular ⟨.polynomial 28,[241, 239, 11],⟨areaIndex (3,4,5),true,(67759/200000)⟩⟩, .support 52 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [28, 44] ⟨areaIndex (0,1,9),true,(127573/1000000)⟩,
   .regular ⟨.polynomial 30,[1],⟨areaIndex (2,3,5),false,(132241/200000)⟩⟩, .regular ⟨.polynomial 31,[15],⟨areaIndex (2,4,5),false,(174329/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(174329/200000)⟩, ⟨areaIndex (2,3,5),false,(132241/200000)⟩, ⟨areaIndex (0,1,9),true,(127573/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(67759/200000)⟩, ⟨areaIndex (2,5,8),true,(177057/500000)⟩, ⟨areaIndex (2,4,7),true,(161887/500000)⟩,
   ⟨areaIndex (0,8,9),true,(63807/200000)⟩, ⟨areaIndex (0,2,8),true,(355639/1000000)⟩, ⟨areaIndex (0,2,8),false,(64129/100000)⟩,
   ⟨areaIndex (7,8,9),true,(59051/500000)⟩, ⟨areaIndex (0,3,8),true,(101759/1000000)⟩, ⟨areaIndex (3,5,7),true,(125963/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 31,[32],⟨areaIndex (2,3,4),false,(27681/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[239, 260, 15, 38, 24, 264, 20],⟨areaIndex (2,7,9),true,(98099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[24, 15, 276, 23, 37, 6, 245],⟨areaIndex (5,7,8),true,(123737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[239, 8, 17, 24, 32, 255, 247],⟨areaIndex (3,7,9),true,(50087/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[240, 253, 22, 11, 27, 238],⟨areaIndex (0,8,9),false,(312009/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[241, 254, 23, 12, 282, 5],⟨areaIndex (2,5,8),false,(31231/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[242, 255, 24, 13, 35, 258, 250],⟨areaIndex (3,8,9),true,(61917/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[15, 19, 43, 28, 279, 39, 22],⟨areaIndex (4,5,7),true,(41863/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[242, 25, 14, 26, 290, 36, 271],⟨areaIndex (1,2,8),true,(198013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[10, 20, 256, 22, 25, 9],⟨areaIndex (2,4,7),false,(28247/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[11, 21, 257, 23, 9, 239],⟨areaIndex (3,4,7),false,(44337/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[11, 3, 258, 16, 247, 283],⟨areaIndex (0,4,7),false,(425241/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(425241/1000000)⟩, ⟨areaIndex (3,4,7),false,(44337/100000)⟩, ⟨areaIndex (2,4,7),false,(28247/50000)⟩,
   ⟨areaIndex (1,2,8),true,(198013/1000000)⟩, ⟨areaIndex (4,5,7),true,(41863/200000)⟩, ⟨areaIndex (3,8,9),true,(61917/500000)⟩,
   ⟨areaIndex (2,5,8),false,(31231/50000)⟩, ⟨areaIndex (0,8,9),false,(312009/500000)⟩, ⟨areaIndex (3,7,9),true,(50087/250000)⟩,
   ⟨areaIndex (5,7,8),true,(123737/1000000)⟩, ⟨areaIndex (2,7,9),true,(98099/1000000)⟩, ⟨areaIndex (2,3,4),false,(27681/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[2, 252, 24, 261, 46, 26],⟨areaIndex (0,4,8),true,(147537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[3, 253, 25, 262, 45, 5],⟨areaIndex (4,5,8),true,(38377/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 11, 26, 261, 296, 294, 45],⟨areaIndex (0,1,7),true,(64047/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[244, 1, 258, 260, 289, 29, 285],⟨areaIndex (0,7,8),true,(54099/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[5, 256, 258, 261, 41, 288, 286],⟨areaIndex (0,5,8),true,(93383/1000000)⟩⟩, .regular ⟨.polynomial 32,[1, 257],⟨areaIndex (0,2,4),true,(44253/62500)⟩⟩,
   .regular ⟨.polynomial 33,[2, 258],⟨areaIndex (0,4,9),true,(44253/62500)⟩⟩, .regular ⟨.polynomial 34,[259, 16],⟨areaIndex (2,4,5),true,(723587/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[5, 4, 275],⟨areaIndex (0,1,8),true,(82323/250000)⟩⟩, .regular ⟨.polynomial 35,[31, 8, 266],⟨areaIndex (0,3,4),true,(42787/125000)⟩⟩,
   .regular ⟨.polynomial 36,[296, 288, 18],⟨areaIndex (0,3,9),true,(96587/250000)⟩⟩, .regular ⟨.polynomial 37,[14, 281, 272],⟨areaIndex (1,2,4),true,(384013/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(384013/1000000)⟩, ⟨areaIndex (0,3,9),true,(96587/250000)⟩, ⟨areaIndex (0,3,4),true,(42787/125000)⟩,
   ⟨areaIndex (0,1,8),true,(82323/250000)⟩, ⟨areaIndex (2,4,5),true,(723587/1000000)⟩, ⟨areaIndex (0,4,9),true,(44253/62500)⟩,
   ⟨areaIndex (0,2,4),true,(44253/62500)⟩, ⟨areaIndex (0,5,8),true,(93383/1000000)⟩, ⟨areaIndex (0,7,8),true,(54099/500000)⟩,
   ⟨areaIndex (0,1,7),true,(64047/500000)⟩, ⟨areaIndex (4,5,8),true,(38377/250000)⟩, ⟨areaIndex (0,4,8),true,(147537/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 0,[269, 267, 10],⟨areaIndex (3,4,5),true,(84877/250000)⟩⟩, .regular ⟨.polynomial 53,[305, 6, 27, 297, 263],⟨areaIndex (0,5,9),true,(18679/200000)⟩⟩,
   .regular ⟨.polynomial 51,[4, 296, 300, 298, 14],⟨areaIndex (0,3,5),true,(95199/1000000)⟩⟩, .regular ⟨.polynomial 1,[309, 7, 304, 3, 263],⟨areaIndex (1,2,5),true,(7307/62500)⟩⟩,
   .regular ⟨.polynomial 2,[310, 47, 10, 291, 261],⟨areaIndex (0,2,9),true,(99507/1000000)⟩⟩, .regular ⟨.polynomial 40,[265, 30, 306, 45, 9],⟨areaIndex (0,2,3),false,(788607/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[12, 277, 307, 35, 30],⟨areaIndex (0,2,7),true,(11009/100000)⟩⟩, .regular ⟨.polynomial 4,[3, 50, 294, 11, 264],⟨areaIndex (2,5,9),true,(105121/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[48, 0, 284, 12, 33],⟨areaIndex (2,4,9),true,(6109/50000)⟩⟩, .regular ⟨.polynomial 42,[15, 273, 47, 282, 23],⟨areaIndex (0,4,8),true,(7379/50000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 1, 15, 283, 270],⟨areaIndex (4,8,9),true,(95203/1000000)⟩⟩, .regular ⟨.polynomial 43,[15, 279, 2, 10, 263],⟨areaIndex (2,3,4),true,(128749/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(128749/1000000)⟩, ⟨areaIndex (4,8,9),true,(95203/1000000)⟩, ⟨areaIndex (0,4,8),true,(7379/50000)⟩,
   ⟨areaIndex (2,4,9),true,(6109/50000)⟩, ⟨areaIndex (2,5,9),true,(105121/1000000)⟩, ⟨areaIndex (0,2,7),true,(11009/100000)⟩,
   ⟨areaIndex (0,2,3),false,(788607/1000000)⟩, ⟨areaIndex (0,2,9),true,(99507/1000000)⟩, ⟨areaIndex (1,2,5),true,(7307/62500)⟩,
   ⟨areaIndex (0,3,5),true,(95199/1000000)⟩, ⟨areaIndex (0,5,9),true,(18679/200000)⟩, ⟨areaIndex (3,4,5),true,(84877/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 44,[16, 276, 285, 28, 26],⟨areaIndex (4,5,8),true,(153573/1000000)⟩⟩, .regular ⟨.polynomial 11,[15, 284, 283, 314, 311, 17, 38],⟨areaIndex (0,4,7),true,(4729/25000)⟩⟩,
   .regular ⟨.polynomial 45,[16, 36, 282, 7, 15, 43, 272],⟨areaIndex (2,3,7),true,(7677/40000)⟩⟩, .regular ⟨.polynomial 14,[44, 282, 279, 292, 288, 50, 268],⟨areaIndex (2,7,8),true,(137847/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[20, 314, 312, 1, 317, 286, 276],⟨areaIndex (3,5,7),true,(63043/500000)⟩⟩, .regular ⟨.polynomial 16,[313, 34, 15, 286, 22, 284, 269],⟨areaIndex (0,3,8),true,(25463/250000)⟩⟩,
   .regular ⟨.polynomial 49,[286, 2, 9, 284, 294, 282, 41],⟨areaIndex (7,8,9),true,(59303/500000)⟩⟩, .regular ⟨.polynomial 21,[279, 9, 292],⟨areaIndex (0,2,8),false,(320241/500000)⟩⟩,
   .regular ⟨.polynomial 22,[13, 28, 4],⟨areaIndex (0,2,8),true,(71227/200000)⟩⟩, .regular ⟨.polynomial 50,[29, 311, 2],⟨areaIndex (0,8,9),true,(79951/250000)⟩⟩,
   .regular ⟨.polynomial 26,[295, 6, 286],⟨areaIndex (2,4,7),true,(323847/1000000)⟩⟩, .regular ⟨.polynomial 27,[294, 7, 44],⟨areaIndex (2,5,8),true,(44323/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(44323/125000)⟩, ⟨areaIndex (2,4,7),true,(323847/1000000)⟩, ⟨areaIndex (0,8,9),true,(79951/250000)⟩,
   ⟨areaIndex (0,2,8),true,(71227/200000)⟩, ⟨areaIndex (0,2,8),false,(320241/500000)⟩, ⟨areaIndex (7,8,9),true,(59303/500000)⟩,
   ⟨areaIndex (0,3,8),true,(25463/250000)⟩, ⟨areaIndex (3,5,7),true,(63043/500000)⟩, ⟨areaIndex (2,7,8),true,(137847/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(7677/40000)⟩, ⟨areaIndex (0,4,7),true,(4729/25000)⟩, ⟨areaIndex (4,5,8),true,(153573/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 28,[293, 291, 11],⟨areaIndex (3,4,5),true,(339573/1000000)⟩⟩, .support 52 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [28, 44] ⟨areaIndex (0,1,9),true,(128427/1000000)⟩,
   .regular ⟨.polynomial 30,[1],⟨areaIndex (2,3,5),false,(660427/1000000)⟩⟩, .regular ⟨.polynomial 31,[15],⟨areaIndex (2,4,5),false,(871251/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[32],⟨areaIndex (2,3,4),false,(276413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[291, 312, 15, 38, 24, 316, 20],⟨areaIndex (2,7,9),true,(98219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[24, 15, 328, 23, 37, 6, 297],⟨areaIndex (5,7,8),true,(123941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[291, 8, 17, 24, 32, 307, 299],⟨areaIndex (3,7,9),true,(25103/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[292, 305, 22, 11, 27, 290],⟨areaIndex (0,8,9),false,(623089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[293, 306, 23, 12, 334, 5],⟨areaIndex (2,5,8),false,(311767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[294, 307, 24, 13, 35, 310, 302],⟨areaIndex (3,8,9),true,(30991/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[15, 19, 43, 28, 331, 39, 22],⟨areaIndex (4,5,7),true,(104969/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(104969/500000)⟩, ⟨areaIndex (3,8,9),true,(30991/250000)⟩, ⟨areaIndex (2,5,8),false,(311767/500000)⟩,
   ⟨areaIndex (0,8,9),false,(623089/1000000)⟩, ⟨areaIndex (3,7,9),true,(25103/125000)⟩, ⟨areaIndex (5,7,8),true,(123941/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(98219/1000000)⟩, ⟨areaIndex (2,3,4),false,(276413/1000000)⟩, ⟨areaIndex (2,4,5),false,(871251/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(660427/1000000)⟩, ⟨areaIndex (0,1,9),true,(128427/1000000)⟩, ⟨areaIndex (3,4,5),true,(339573/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[294, 25, 14, 26, 342, 36, 323],⟨areaIndex (1,2,8),true,(159/800)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[10, 20, 308, 22, 25, 9],⟨areaIndex (2,4,7),false,(282049/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[11, 21, 309, 23, 9, 291],⟨areaIndex (3,4,7),false,(443071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[11, 3, 310, 16, 11],⟨areaIndex (4,5,7),false,(113601/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[2, 304, 24, 313, 46, 26],⟨areaIndex (0,4,8),true,(73959/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[3, 305, 25, 314, 45, 5],⟨areaIndex (4,5,8),true,(30781/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 11, 26, 313, 348, 346, 45],⟨areaIndex (0,1,7),true,(64121/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[296, 1, 310, 312, 341, 29, 337],⟨areaIndex (0,7,8),true,(108311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[5, 308, 310, 313, 41, 340, 338],⟨areaIndex (0,5,8),true,(93461/1000000)⟩⟩, .regular ⟨.polynomial 32,[1, 309],⟨areaIndex (0,2,4),true,(708161/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 310],⟨areaIndex (0,4,9),true,(708161/1000000)⟩⟩, .regular ⟨.polynomial 34,[311, 16],⟨areaIndex (2,4,5),true,(723791/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(723791/1000000)⟩, ⟨areaIndex (0,4,9),true,(708161/1000000)⟩, ⟨areaIndex (0,2,4),true,(708161/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(93461/1000000)⟩, ⟨areaIndex (0,7,8),true,(108311/1000000)⟩, ⟨areaIndex (0,1,7),true,(64121/500000)⟩,
   ⟨areaIndex (4,5,8),true,(30781/200000)⟩, ⟨areaIndex (0,4,8),true,(73959/500000)⟩, ⟨areaIndex (4,5,7),false,(113601/250000)⟩,
   ⟨areaIndex (3,4,7),false,(443071/1000000)⟩, ⟨areaIndex (2,4,7),false,(282049/500000)⟩, ⟨areaIndex (1,2,8),true,(159/800)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 47,[5, 4, 327],⟨areaIndex (0,1,8),true,(329553/1000000)⟩⟩, .regular ⟨.polynomial 35,[31, 8, 318],⟨areaIndex (0,3,4),true,(34277/100000)⟩⟩,
   .regular ⟨.polynomial 36,[348, 340, 18],⟨areaIndex (0,3,9),true,(48353/125000)⟩⟩, .regular ⟨.polynomial 37,[14, 333, 324],⟨areaIndex (1,2,4),true,(1539/4000)⟩⟩,
   .regular ⟨.polynomial 0,[321, 319, 10],⟨areaIndex (3,4,5),true,(67981/200000)⟩⟩, .regular ⟨.polynomial 53,[357, 6, 27, 349, 315],⟨areaIndex (0,5,9),true,(93503/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[360, 6, 355, 2, 314],⟨areaIndex (1,2,5),true,(117011/1000000)⟩⟩, .regular ⟨.polynomial 2,[361, 46, 9, 342, 312],⟨areaIndex (0,2,9),true,(9959/100000)⟩⟩,
   .regular ⟨.polynomial 40,[316, 29, 357, 44, 8],⟨areaIndex (0,2,3),false,(787387/1000000)⟩⟩, .regular ⟨.polynomial 3,[11, 328, 358, 34, 29],⟨areaIndex (0,2,7),true,(110159/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[3, 49, 345, 10, 315],⟨areaIndex (2,5,9),true,(3289/31250)⟩⟩, .regular ⟨.polynomial 41,[47, 0, 335, 11, 32],⟨areaIndex (2,4,9),true,(3061/25000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(3061/25000)⟩, ⟨areaIndex (2,5,9),true,(3289/31250)⟩, ⟨areaIndex (0,2,7),true,(110159/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(787387/1000000)⟩, ⟨areaIndex (0,2,9),true,(9959/100000)⟩, ⟨areaIndex (1,2,5),true,(117011/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(93503/1000000)⟩, ⟨areaIndex (3,4,5),true,(67981/200000)⟩, ⟨areaIndex (1,2,4),true,(1539/4000)⟩,
   ⟨areaIndex (0,3,9),true,(48353/125000)⟩, ⟨areaIndex (0,3,4),true,(34277/100000)⟩, ⟨areaIndex (0,1,8),true,(329553/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 42,[14, 324, 46, 333, 22],⟨areaIndex (0,4,8),true,(4623/31250)⟩⟩, .regular ⟨.polynomial 48,[0, 1, 14, 334, 321],⟨areaIndex (4,8,9),true,(95307/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 330, 2, 9, 314],⟨areaIndex (2,3,4),true,(128933/1000000)⟩⟩, .regular ⟨.polynomial 44,[15, 327, 336, 27, 25],⟨areaIndex (4,5,8),true,(153939/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[360, 47, 358, 11, 24],⟨areaIndex (0,3,5),true,(95371/1000000)⟩⟩, .regular ⟨.polynomial 11,[15, 336, 335, 366, 363, 17, 38],⟨areaIndex (0,4,7),true,(189479/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[16, 36, 334, 8, 15, 43, 324],⟨areaIndex (2,3,7),true,(192239/1000000)⟩⟩, .regular ⟨.polynomial 14,[44, 334, 331, 344, 340, 50, 320],⟨areaIndex (2,7,8),true,(68939/500000)⟩⟩,
   .regular ⟨.polynomial 15,[20, 366, 364, 1, 369, 338, 328],⟨areaIndex (3,5,7),true,(6307/50000)⟩⟩, .regular ⟨.polynomial 16,[365, 34, 15, 338, 22, 336, 321],⟨areaIndex (0,3,8),true,(101891/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[338, 2, 10, 336, 346, 334, 41],⟨areaIndex (7,8,9),true,(59437/500000)⟩⟩, .regular ⟨.polynomial 21,[331, 10, 344],⟨areaIndex (0,2,8),false,(320063/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(320063/500000)⟩, ⟨areaIndex (7,8,9),true,(59437/500000)⟩, ⟨areaIndex (0,3,8),true,(101891/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(6307/50000)⟩, ⟨areaIndex (2,7,8),true,(68939/500000)⟩, ⟨areaIndex (2,3,7),true,(192239/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(189479/1000000)⟩, ⟨areaIndex (0,3,5),true,(95371/1000000)⟩, ⟨areaIndex (4,5,8),true,(153939/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(128933/1000000)⟩, ⟨areaIndex (4,8,9),true,(95307/1000000)⟩, ⟨areaIndex (0,4,8),true,(4623/31250)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 22,[14, 28, 4],⟨areaIndex (0,2,8),true,(89087/250000)⟩⟩, .regular ⟨.polynomial 50,[29, 363, 2],⟨areaIndex (0,8,9),true,(64037/200000)⟩⟩,
   .regular ⟨.polynomial 26,[347, 6, 338],⟨areaIndex (2,4,7),true,(161939/500000)⟩⟩, .regular ⟨.polynomial 27,[346, 7, 44],⟨areaIndex (2,5,8),true,(354819/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[345, 343, 12],⟨areaIndex (3,4,5),true,(339939/1000000)⟩⟩, .support 52 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [28, 44] ⟨areaIndex (0,1,9),true,(32207/250000)⟩,
   .regular ⟨.polynomial 30,[1],⟨areaIndex (2,3,5),false,(660061/1000000)⟩⟩, .regular ⟨.polynomial 31,[16],⟨areaIndex (2,4,5),false,(871067/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[32],⟨areaIndex (2,3,4),false,(276209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[343, 364, 15, 38, 25, 368, 21],⟨areaIndex (2,7,9),true,(98273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[25, 15, 380, 24, 37, 6, 349],⟨areaIndex (5,7,8),true,(31009/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[343, 8, 17, 25, 32, 359, 351],⟨areaIndex (3,7,9),true,(201009/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(201009/1000000)⟩, ⟨areaIndex (5,7,8),true,(31009/250000)⟩, ⟨areaIndex (2,7,9),true,(98273/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(276209/1000000)⟩, ⟨areaIndex (2,4,5),false,(871067/1000000)⟩, ⟨areaIndex (2,3,5),false,(660061/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(32207/250000)⟩, ⟨areaIndex (3,4,5),true,(339939/1000000)⟩, ⟨areaIndex (2,5,8),true,(354819/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(161939/500000)⟩, ⟨areaIndex (0,8,9),true,(64037/200000)⟩, ⟨areaIndex (0,2,8),true,(89087/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[344, 357, 23, 11, 28, 342],⟨areaIndex (0,8,9),false,(15567/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[345, 358, 24, 12, 386, 5],⟨areaIndex (2,5,8),false,(77881/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[346, 359, 25, 13, 35, 362, 354],⟨areaIndex (3,8,9),true,(62007/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[15, 19, 43, 29, 383, 39, 23],⟨areaIndex (4,5,7),true,(105109/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[346, 26, 14, 27, 394, 36, 375],⟨areaIndex (1,2,8),true,(24893/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[10, 20, 360, 22, 26, 9],⟨areaIndex (2,4,7),false,(563707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[11, 21, 361, 23, 9, 343],⟨areaIndex (3,4,7),false,(442929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[11, 3, 362, 16, 11],⟨areaIndex (4,5,7),false,(454189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[2, 356, 24, 365, 46, 26],⟨areaIndex (0,4,8),true,(37023/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[3, 357, 25, 366, 45, 5],⟨areaIndex (4,5,8),true,(38523/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 11, 26, 365, 400, 398, 45],⟨areaIndex (0,1,7),true,(128309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[348, 1, 362, 364, 393, 29, 389],⟨areaIndex (0,7,8),true,(54181/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(54181/500000)⟩, ⟨areaIndex (0,1,7),true,(128309/1000000)⟩, ⟨areaIndex (4,5,8),true,(38523/250000)⟩,
   ⟨areaIndex (0,4,8),true,(37023/250000)⟩, ⟨areaIndex (4,5,7),false,(454189/1000000)⟩, ⟨areaIndex (3,4,7),false,(442929/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(563707/1000000)⟩, ⟨areaIndex (1,2,8),true,(24893/125000)⟩, ⟨areaIndex (4,5,7),true,(105109/500000)⟩,
   ⟨areaIndex (3,8,9),true,(62007/500000)⟩, ⟨areaIndex (2,5,8),false,(77881/125000)⟩, ⟨areaIndex (0,8,9),false,(15567/25000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[5, 360, 362, 365, 31, 392, 390],⟨areaIndex (0,5,8),true,(93497/1000000)⟩⟩, .regular ⟨.polynomial 32,[1, 361],⟨areaIndex (0,2,4),true,(177053/250000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 362],⟨areaIndex (0,4,9),true,(177053/250000)⟩⟩, .regular ⟨.polynomial 34,[363, 16],⟨areaIndex (2,4,5),true,(361943/500000)⟩⟩,
   .regular ⟨.polynomial 47,[5, 4, 379],⟨areaIndex (0,1,8),true,(329671/1000000)⟩⟩, .regular ⟨.polynomial 35,[31, 8, 370],⟨areaIndex (0,3,4),true,(342983/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[400, 392, 18],⟨areaIndex (0,3,9),true,(387009/1000000)⟩⟩, .regular ⟨.polynomial 37,[14, 385, 376],⟨areaIndex (1,2,4),true,(48143/125000)⟩⟩,
   .regular ⟨.polynomial 0,[373, 371, 10],⟨areaIndex (3,4,5),true,(85023/250000)⟩⟩, .regular ⟨.polynomial 53,[409, 6, 27, 401, 367],⟨areaIndex (0,5,9),true,(93553/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[412, 6, 407, 2, 366],⟨areaIndex (1,2,5),true,(117063/1000000)⟩⟩, .regular ⟨.polynomial 2,[413, 47, 9, 394, 364],⟨areaIndex (0,2,9),true,(99627/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(99627/1000000)⟩, ⟨areaIndex (1,2,5),true,(117063/1000000)⟩, ⟨areaIndex (0,5,9),true,(93553/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(85023/250000)⟩, ⟨areaIndex (1,2,4),true,(48143/125000)⟩, ⟨areaIndex (0,3,9),true,(387009/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(342983/1000000)⟩, ⟨areaIndex (0,1,8),true,(329671/1000000)⟩, ⟨areaIndex (2,4,5),true,(361943/500000)⟩,
   ⟨areaIndex (0,4,9),true,(177053/250000)⟩, ⟨areaIndex (0,2,4),true,(177053/250000)⟩, ⟨areaIndex (0,5,8),true,(93497/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 40,[368, 29, 409, 45, 8],⟨areaIndex (0,2,3),false,(157363/200000)⟩⟩, .regular ⟨.polynomial 3,[11, 380, 410, 34, 29],⟨areaIndex (0,2,7),true,(110191/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[3, 50, 397, 10, 367],⟨areaIndex (2,5,9),true,(105307/1000000)⟩⟩, .regular ⟨.polynomial 41,[48, 0, 387, 11, 32],⟨areaIndex (2,4,9),true,(61281/500000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 376, 46, 385, 22],⟨areaIndex (0,4,8),true,(1481/10000)⟩⟩, .regular ⟨.polynomial 48,[0, 1, 14, 386, 373],⟨areaIndex (4,8,9),true,(23839/250000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 382, 2, 9, 366],⟨areaIndex (2,3,4),true,(6451/50000)⟩⟩, .regular ⟨.polynomial 44,[15, 379, 388, 27, 25],⟨areaIndex (4,5,8),true,(154107/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[412, 47, 410, 11, 24],⟨areaIndex (0,3,5),true,(19093/200000)⟩⟩, .regular ⟨.polynomial 11,[15, 388, 387, 418, 415, 17, 38],⟨areaIndex (0,4,7),true,(189627/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[16, 36, 386, 8, 15, 43, 376],⟨areaIndex (2,3,7),true,(192369/1000000)⟩⟩, .regular ⟨.polynomial 14,[44, 386, 383, 396, 392, 50, 372],⟨areaIndex (2,7,8),true,(137891/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(137891/1000000)⟩, ⟨areaIndex (2,3,7),true,(192369/1000000)⟩, ⟨areaIndex (0,4,7),true,(189627/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(19093/200000)⟩, ⟨areaIndex (4,5,8),true,(154107/1000000)⟩, ⟨areaIndex (2,3,4),true,(6451/50000)⟩,
   ⟨areaIndex (4,8,9),true,(23839/250000)⟩, ⟨areaIndex (0,4,8),true,(1481/10000)⟩, ⟨areaIndex (2,4,9),true,(61281/500000)⟩,
   ⟨areaIndex (2,5,9),true,(105307/1000000)⟩, ⟨areaIndex (0,2,7),true,(110191/1000000)⟩, ⟨areaIndex (0,2,3),false,(157363/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 15,[20, 418, 416, 1, 421, 390, 380],⟨areaIndex (3,5,7),true,(31541/250000)⟩⟩, .regular ⟨.polynomial 16,[417, 34, 15, 390, 22, 388, 373],⟨areaIndex (0,3,8),true,(101907/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[390, 2, 10, 388, 398, 386, 41],⟨areaIndex (7,8,9),true,(3719/31250)⟩⟩, .regular ⟨.polynomial 21,[383, 10, 396],⟨areaIndex (0,2,8),false,(319981/500000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 28, 4],⟨areaIndex (0,2,8),true,(89111/250000)⟩⟩, .regular ⟨.polynomial 50,[29, 415, 2],⟨areaIndex (0,8,9),true,(32037/100000)⟩⟩,
   .regular ⟨.polynomial 26,[399, 6, 390],⟨areaIndex (2,4,7),true,(323891/1000000)⟩⟩, .regular ⟨.polynomial 27,[398, 7, 44],⟨areaIndex (2,5,8),true,(354927/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[397, 395, 12],⟨areaIndex (3,4,5),true,(340107/1000000)⟩⟩, .support 52 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [28, 44] ⟨areaIndex (0,1,9),true,(64503/500000)⟩,
   .regular ⟨.polynomial 30,[1],⟨areaIndex (2,3,5),false,(659893/1000000)⟩⟩, .regular ⟨.polynomial 31,[16],⟨areaIndex (2,4,5),false,(43549/50000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(43549/50000)⟩, ⟨areaIndex (2,3,5),false,(659893/1000000)⟩, ⟨areaIndex (0,1,9),true,(64503/500000)⟩,
   ⟨areaIndex (3,4,5),true,(340107/1000000)⟩, ⟨areaIndex (2,5,8),true,(354927/1000000)⟩, ⟨areaIndex (2,4,7),true,(323891/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(32037/100000)⟩, ⟨areaIndex (0,2,8),true,(89111/250000)⟩, ⟨areaIndex (0,2,8),false,(319981/500000)⟩,
   ⟨areaIndex (7,8,9),true,(3719/31250)⟩, ⟨areaIndex (0,3,8),true,(101907/1000000)⟩, ⟨areaIndex (3,5,7),true,(31541/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 31,[32],⟨areaIndex (2,3,4),false,(138057/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[395, 416, 15, 38, 25, 420, 21],⟨areaIndex (2,7,9),true,(98299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[25, 15, 432, 24, 37, 6, 401],⟨areaIndex (5,7,8),true,(1551/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[395, 8, 17, 25, 32, 411, 403],⟨areaIndex (3,7,9),true,(201081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[396, 409, 23, 11, 437, 4],⟨areaIndex (2,5,8),false,(622823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[397, 410, 24, 12, 34, 413, 405],⟨areaIndex (3,8,9),true,(124033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[14, 18, 42, 28, 434, 38, 22],⟨areaIndex (4,5,7),true,(105173/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[397, 25, 13, 26, 445, 35, 426],⟨areaIndex (1,2,8),true,(199349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[9, 19, 411, 21, 25, 8],⟨areaIndex (2,4,7),false,(563527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[10, 20, 412, 22, 8, 394],⟨areaIndex (3,4,7),false,(442863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[1, 406, 22, 415, 44, 24],⟨areaIndex (0,4,8),true,(37043/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[2, 407, 23, 416, 43, 4],⟨areaIndex (4,5,8),true,(77089/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(77089/500000)⟩, ⟨areaIndex (0,4,8),true,(37043/250000)⟩, ⟨areaIndex (3,4,7),false,(442863/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(563527/1000000)⟩, ⟨areaIndex (1,2,8),true,(199349/1000000)⟩, ⟨areaIndex (4,5,7),true,(105173/500000)⟩,
   ⟨areaIndex (3,8,9),true,(124033/1000000)⟩, ⟨areaIndex (2,5,8),false,(622823/1000000)⟩, ⟨areaIndex (3,7,9),true,(201081/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(1551/12500)⟩, ⟨areaIndex (2,7,9),true,(98299/1000000)⟩, ⟨areaIndex (2,3,4),false,(138057/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[7, 9, 24, 415, 450, 448, 43],⟨areaIndex (0,1,7),true,(128339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[398, 1, 412, 414, 443, 27, 439],⟨areaIndex (0,7,8),true,(54193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 410, 412, 415, 29, 442, 440],⟨areaIndex (0,5,8),true,(93517/1000000)⟩⟩, .regular ⟨.polynomial 32,[1, 411],⟨areaIndex (0,2,4),true,(177059/250000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 412],⟨areaIndex (0,4,9),true,(177059/250000)⟩⟩, .regular ⟨.polynomial 34,[413, 14],⟨areaIndex (2,4,5),true,(72393/100000)⟩⟩,
   .regular ⟨.polynomial 35,[28, 7, 419],⟨areaIndex (0,3,4),true,(343079/1000000)⟩⟩, .regular ⟨.polynomial 36,[449, 441, 15],⟨areaIndex (0,3,9),true,(387081/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 434, 425],⟨areaIndex (1,2,4),true,(385349/1000000)⟩⟩, .regular ⟨.polynomial 0,[422, 420, 9],⟨areaIndex (3,4,5),true,(170089/500000)⟩⟩,
   .regular ⟨.polynomial 53,[458, 5, 24, 450, 416],⟨areaIndex (0,5,9),true,(11697/125000)⟩⟩, .regular ⟨.polynomial 1,[461, 5, 456, 2, 415],⟨areaIndex (1,2,5),true,(117089/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(117089/1000000)⟩, ⟨areaIndex (0,5,9),true,(11697/125000)⟩, ⟨areaIndex (3,4,5),true,(170089/500000)⟩,
   ⟨areaIndex (1,2,4),true,(385349/1000000)⟩, ⟨areaIndex (0,3,9),true,(387081/1000000)⟩, ⟨areaIndex (0,3,4),true,(343079/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(72393/100000)⟩, ⟨areaIndex (0,4,9),true,(177059/250000)⟩, ⟨areaIndex (0,2,4),true,(177059/250000)⟩,
   ⟨areaIndex (0,5,8),true,(93517/1000000)⟩, ⟨areaIndex (0,7,8),true,(54193/500000)⟩, ⟨areaIndex (0,1,7),true,(128339/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 2,[462, 44, 8, 443, 413],⟨areaIndex (0,2,9),true,(19929/200000)⟩⟩, .regular ⟨.polynomial 40,[417, 26, 458, 42, 7],⟨areaIndex (0,2,3),false,(786551/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[10, 429, 459, 31, 26],⟨areaIndex (0,2,7),true,(55103/500000)⟩⟩, .regular ⟨.polynomial 4,[3, 47, 446, 9, 416],⟨areaIndex (2,5,9),true,(21067/200000)⟩⟩,
   .regular ⟨.polynomial 41,[45, 0, 436, 10, 29],⟨areaIndex (2,4,9),true,(122619/1000000)⟩⟩, .regular ⟨.polynomial 42,[13, 425, 43, 434, 20],⟨areaIndex (0,4,8),true,(9261/62500)⟩⟩,
   .regular ⟨.polynomial 48,[0, 1, 13, 435, 422],⟨areaIndex (4,8,9),true,(95379/1000000)⟩⟩, .regular ⟨.polynomial 43,[13, 431, 2, 9, 415],⟨areaIndex (2,3,4),true,(6453/50000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 428, 437, 25, 23],⟨areaIndex (4,5,8),true,(30837/200000)⟩⟩, .regular ⟨.polynomial 11,[14, 436, 435, 466, 463, 15, 34],⟨areaIndex (0,4,7),true,(37939/200000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 32, 434, 7, 14, 39, 424],⟨areaIndex (2,3,7),true,(24053/125000)⟩⟩, .regular ⟨.polynomial 14,[40, 434, 431, 444, 440, 46, 420],⟨areaIndex (2,7,8),true,(137897/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(137897/1000000)⟩, ⟨areaIndex (2,3,7),true,(24053/125000)⟩, ⟨areaIndex (0,4,7),true,(37939/200000)⟩,
   ⟨areaIndex (4,5,8),true,(30837/200000)⟩, ⟨areaIndex (2,3,4),true,(6453/50000)⟩, ⟨areaIndex (4,8,9),true,(95379/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(9261/62500)⟩, ⟨areaIndex (2,4,9),true,(122619/1000000)⟩, ⟨areaIndex (2,5,9),true,(21067/200000)⟩,
   ⟨areaIndex (0,2,7),true,(55103/500000)⟩, ⟨areaIndex (0,2,3),false,(786551/1000000)⟩, ⟨areaIndex (0,2,9),true,(19929/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 15,[18, 466, 464, 1, 469, 438, 428],⟨areaIndex (3,5,7),true,(63087/500000)⟩⟩, .regular ⟨.polynomial 16,[465, 31, 14, 438, 20, 436, 421],⟨areaIndex (0,3,8),true,(20383/200000)⟩⟩,
   .regular ⟨.polynomial 49,[438, 2, 9, 436, 446, 434, 37],⟨areaIndex (7,8,9),true,(11907/100000)⟩⟩, .regular ⟨.polynomial 21,[431, 9, 444],⟨areaIndex (0,2,8),false,(319943/500000)⟩⟩,
   .regular ⟨.polynomial 50,[26, 462, 1],⟨areaIndex (0,8,9),true,(40057/125000)⟩⟩, .regular ⟨.polynomial 26,[446, 5, 437],⟨areaIndex (2,4,7),true,(323897/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[445, 6, 39],⟨areaIndex (2,5,8),true,(354977/1000000)⟩⟩, .regular ⟨.polynomial 28,[444, 442, 10],⟨areaIndex (3,4,5),true,(68037/200000)⟩⟩,
   .regular ⟨.polynomial 30,[0],⟨areaIndex (2,3,5),false,(131963/200000)⟩⟩, .regular ⟨.polynomial 31,[13],⟨areaIndex (2,4,5),false,(43547/50000)⟩⟩,
   .regular ⟨.polynomial 31,[28],⟨areaIndex (2,3,4),false,(27607/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[441, 462, 13, 34, 22, 466, 18],⟨areaIndex (2,7,9),true,(98311/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(98311/1000000)⟩, ⟨areaIndex (2,3,4),false,(27607/100000)⟩, ⟨areaIndex (2,4,5),false,(43547/50000)⟩,
   ⟨areaIndex (2,3,5),false,(131963/200000)⟩, ⟨areaIndex (3,4,5),true,(68037/200000)⟩, ⟨areaIndex (2,5,8),true,(354977/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(323897/1000000)⟩, ⟨areaIndex (0,8,9),true,(40057/125000)⟩, ⟨areaIndex (0,2,8),false,(319943/500000)⟩,
   ⟨areaIndex (7,8,9),true,(11907/100000)⟩, ⟨areaIndex (0,3,8),true,(20383/200000)⟩, ⟨areaIndex (3,5,7),true,(63087/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[22, 13, 478, 21, 33, 5, 447],⟨areaIndex (5,7,8),true,(62051/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[441, 7, 15, 22, 29, 457, 449],⟨areaIndex (3,7,9),true,(20111/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[10, 14, 36, 23, 478, 32, 17],⟨areaIndex (4,5,7),true,(105203/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[441, 20, 10, 21, 489, 30, 470],⟨areaIndex (1,2,8),true,(49863/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[7, 15, 455, 17, 20, 6],⟨areaIndex (2,4,7),false,(112689/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[0, 449, 17, 458, 37, 19],⟨areaIndex (0,4,8),true,(9263/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[1, 450, 18, 459, 36, 3],⟨areaIndex (4,5,8),true,(154217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[440, 0, 454, 456, 485, 21, 481],⟨areaIndex (0,7,8),true,(108397/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 452],⟨areaIndex (0,2,4),true,(708247/1000000)⟩⟩, .regular ⟨.polynomial 33,[1, 453],⟨areaIndex (0,4,9),true,(708247/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[454, 9],⟨areaIndex (2,4,5),true,(45247/62500)⟩⟩, .regular ⟨.polynomial 35,[21, 5, 460],⟨areaIndex (0,3,4),true,(343123/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(343123/1000000)⟩, ⟨areaIndex (2,4,5),true,(45247/62500)⟩, ⟨areaIndex (0,4,9),true,(708247/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(708247/1000000)⟩, ⟨areaIndex (0,7,8),true,(108397/1000000)⟩, ⟨areaIndex (4,5,8),true,(154217/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(9263/62500)⟩, ⟨areaIndex (2,4,7),false,(112689/200000)⟩, ⟨areaIndex (1,2,8),true,(49863/250000)⟩,
   ⟨areaIndex (4,5,7),true,(105203/500000)⟩, ⟨areaIndex (3,7,9),true,(20111/100000)⟩, ⟨areaIndex (5,7,8),true,(62051/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 36,[490, 482, 10],⟨areaIndex (0,3,9),true,(38711/100000)⟩⟩, .regular ⟨.polynomial 37,[9, 475, 466],⟨areaIndex (1,2,4),true,(96363/250000)⟩⟩,
   .regular ⟨.polynomial 1,[500, 3, 495, 0, 454],⟨areaIndex (1,2,5),true,(58551/500000)⟩⟩, .regular ⟨.polynomial 3,[6, 466, 496, 21, 17],⟨areaIndex (0,2,7),true,(110213/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 35, 483, 5, 453],⟨areaIndex (2,5,9),true,(26337/250000)⟩⟩, .regular ⟨.polynomial 41,[33, 0, 473, 6, 20],⟨areaIndex (2,4,9),true,(61323/500000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 462, 32, 471, 13],⟨areaIndex (0,4,8),true,(14821/100000)⟩⟩, .regular ⟨.polynomial 48,[0, 1, 9, 472, 459],⟨areaIndex (4,8,9),true,(95389/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 464, 473, 17, 15],⟨areaIndex (4,5,8),true,(154221/1000000)⟩⟩, .regular ⟨.polynomial 11,[9, 472, 471, 502, 499, 10, 24],⟨areaIndex (0,4,7),true,(189727/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 22, 470, 6, 9, 28, 460],⟨areaIndex (2,3,7),true,(192447/1000000)⟩⟩, .regular ⟨.polynomial 14,[29, 470, 467, 480, 476, 34, 456],⟨areaIndex (2,7,8),true,(1379/10000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(1379/10000)⟩, ⟨areaIndex (2,3,7),true,(192447/1000000)⟩, ⟨areaIndex (0,4,7),true,(189727/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(154221/1000000)⟩, ⟨areaIndex (4,8,9),true,(95389/1000000)⟩, ⟨areaIndex (0,4,8),true,(14821/100000)⟩,
   ⟨areaIndex (2,4,9),true,(61323/500000)⟩, ⟨areaIndex (2,5,9),true,(26337/250000)⟩, ⟨areaIndex (0,2,7),true,(110213/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(58551/500000)⟩, ⟨areaIndex (1,2,4),true,(96363/250000)⟩, ⟨areaIndex (0,3,9),true,(38711/100000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 15,[13, 502, 500, 1, 505, 474, 464],⟨areaIndex (3,5,7),true,(126179/1000000)⟩⟩, .regular ⟨.polynomial 49,[473, 1, 7, 471, 481, 469, 26],⟨areaIndex (7,8,9),true,(119099/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[479, 2, 470],⟨areaIndex (2,4,7),true,(3239/10000)⟩⟩, .regular ⟨.polynomial 28,[476, 474, 6],⟨areaIndex (3,4,5),true,(340221/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[472, 8, 2],⟨areaIndex (4,7,9),true,(9609/31250)⟩⟩, .regular ⟨.polynomial 30,[1],⟨areaIndex (2,3,5),false,(659779/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[19],⟨areaIndex (2,3,4),false,(17253/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[469, 2, 501, 9, 517, 17, 498],⟨areaIndex (1,2,7),true,(1936/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[2, 7, 483, 9, 2],⟨areaIndex (2,3,7),false,(2203/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[3, 8, 484, 10, 2, 466],⟨areaIndex (3,4,7),false,(442819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, true⟩,[0, 478, 480, 483, 3, 1],⟨areaIndex (2,3,8),false,(78377/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(78377/250000)⟩, ⟨areaIndex (3,4,7),false,(442819/1000000)⟩, ⟨areaIndex (2,3,7),false,(2203/5000)⟩,
   ⟨areaIndex (1,2,7),true,(1936/15625)⟩, ⟨areaIndex (2,3,4),false,(17253/62500)⟩, ⟨areaIndex (2,3,5),false,(659779/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(9609/31250)⟩, ⟨areaIndex (3,4,5),true,(340221/1000000)⟩, ⟨areaIndex (2,4,7),true,(3239/10000)⟩,
   ⟨areaIndex (7,8,9),true,(119099/1000000)⟩, ⟨areaIndex (3,5,7),true,(126179/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(38711/100000)⟩,
   ⟨areaIndex (0,4,7),true,(189727/1000000)⟩, ⟨areaIndex (0,4,9),true,(708247/1000000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(96363/250000)⟩, ⟨areaIndex (1,2,7),true,(1936/15625)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),false,(17253/62500)⟩,
   ⟨areaIndex (2,3,5),false,(659779/1000000)⟩, ⟨areaIndex (2,3,8),false,(78377/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(3239/10000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(340221/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state38.contains) = true := by decide +kernel
  intro e he
  exact hb39 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpppmmpmStage0
