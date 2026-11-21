module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmpppmmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpppmmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119979/1000000),(812303/1000000)), ((21139/200000),(247689/500000)), ((503757/1000000),(44039/50000)), ((83193/200000),(899957/1000000)), ((503757/1000000),(44039/50000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105679/1000000),(139229/250000)), ((212979/1000000),(716393/1000000)), ((200647/500000),(393913/500000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119979/1000000),(23051/50000))]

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
  [⟨areaIndex (4,5,9),false,(21118338727/25000000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,5),false,(44039/50000)⟩,
   ⟨areaIndex (2,3,5),false,(949602638449/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(44039/50000)⟩, ⟨areaIndex (1,2,4),false,(155017/200000)⟩,
   ⟨areaIndex (0,4,9),false,(880021/1000000)⟩, ⟨areaIndex (0,3,9),false,(389989/500000)⟩, ⟨areaIndex (0,2,4),false,(44039/50000)⟩,
   ⟨areaIndex (0,2,3),false,(22237672253/25000000000)⟩, ⟨areaIndex (0,1,4),false,(404220600403/500000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(5961/50000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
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
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (21118338727/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (44039/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (949602638449/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (44039/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (155017/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880021/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (389989/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (44039/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (22237672253/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (404220600403/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (5961/50000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation21 : Relation := .affine (0,2,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,3,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,2,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,3,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,4,7,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,5,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (3,4,5,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((1),[(3,4,7),(3,4,5)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(3,5,7)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 7) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(4,7,8)]), ((-1),[(5,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,3,4) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,3,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (1,2,4) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,3,4) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨0,2,4,7,8⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨4,0,2,7,8⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨4,2,5,7,8⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 2 7 0 3 4 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def terms45 : SignedPoly := [((1),[(2,4,7),(3,4,7)]), ((-1023/1000),[(2,4,7)]), ((1023/1000),[(2,3,7)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation46 : Relation := .fan (0,1,4) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (0,1,8) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 7 8 2 3 4 9

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,2,4,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,4,7,9)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,7,8,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def terms55 : SignedPoly := [((-1),[(0,1,8),(0,8,9)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,9)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation56 : Relation := .plucker ⟨0,3,4,5,7⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56]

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
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 17, 15],⟨areaIndex (4,5,8),false,(79607/200000)⟩⟩, .regular ⟨.polynomial 1,[55, 24, 50, 37, 9],⟨areaIndex (1,2,5),true,(102737/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[56, 22, 52, 37, 7],⟨areaIndex (0,2,9),true,(94429/1000000)⟩⟩, .regular ⟨.polynomial 3,[53, 22, 52, 25, 5],⟨areaIndex (0,2,7),true,(102737/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 24, 39, 27, 9],⟨areaIndex (2,5,9),true,(95597/1000000)⟩⟩, .regular ⟨.polynomial 5,[31, 24, 30, 27, 7],⟨areaIndex (2,3,7),true,(144351/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[59, 27, 56, 36, 11],⟨areaIndex (0,4,8),true,(116747/1000000)⟩⟩, .regular ⟨.polynomial 7,[39, 28, 37, 30, 12],⟨areaIndex (4,5,8),true,(116747/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 24, 51, 32, 15],⟨areaIndex (2,4,9),true,(94007/1000000)⟩⟩, .regular ⟨.polynomial 9,[56, 31, 51, 35, 55, 32, 17],⟨areaIndex (3,5,7),true,(4613/40000)⟩⟩,
   .regular ⟨.polynomial 10,[43, 31, 25, 46, 38, 36, 12],⟨areaIndex (1,3,8),true,(13893/125000)⟩⟩, .regular ⟨.polynomial 11,[59, 30, 29, 60, 57, 34, 14],⟨areaIndex (0,4,7),true,(24523/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(24523/200000)⟩, ⟨areaIndex (1,3,8),true,(13893/125000)⟩, ⟨areaIndex (3,5,7),true,(4613/40000)⟩,
   ⟨areaIndex (2,4,9),true,(94007/1000000)⟩, ⟨areaIndex (4,5,8),true,(116747/1000000)⟩, ⟨areaIndex (0,4,8),true,(116747/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(144351/1000000)⟩, ⟨areaIndex (2,5,9),true,(95597/1000000)⟩, ⟨areaIndex (0,2,7),true,(102737/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(94429/1000000)⟩, ⟨areaIndex (1,2,5),true,(102737/1000000)⟩, ⟨areaIndex (4,5,8),false,(79607/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[46, 31, 30, 10, 43, 37, 14],⟨areaIndex (1,3,7),true,(105923/1000000)⟩⟩, .regular ⟨.polynomial 13,[49, 28, 34, 46, 43, 38, 14],⟨areaIndex (1,2,8),true,(176901/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[36, 29, 26, 39, 35, 4, 15],⟨areaIndex (2,7,8),true,(32257/250000)⟩⟩, .regular ⟨.polynomial 15,[38, 61, 59, 9, 64, 33, 23],⟨areaIndex (3,5,7),true,(117979/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[60, 29, 56, 33, 59, 31, 16],⟨areaIndex (0,3,8),true,(48441/500000)⟩⟩, .regular ⟨.polynomial 17,[39, 62, 5, 41, 13, 33, 25],⟨areaIndex (3,7,9),true,(112171/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[43, 30, 2, 39, 37, 35, 17],⟨areaIndex (2,3,7),true,(36621/250000)⟩⟩, .regular ⟨.polynomial 19,[42, 58, 63, 4, 68, 31, 27],⟨areaIndex (5,7,8),true,(96721/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[71, 66, 7],⟨areaIndex (0,1,3),true,(291923/1000000)⟩⟩, .regular ⟨.polynomial 21,[17, 60, 6],⟨areaIndex (0,2,8),true,(64953/200000)⟩⟩,
   .regular ⟨.polynomial 22,[68, 60, 4],⟨areaIndex (0,3,9),true,(298171/1000000)⟩⟩, .regular ⟨.polynomial 23,[9, 53, 44],⟨areaIndex (1,2,4),true,(362901/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(362901/1000000)⟩, ⟨areaIndex (0,3,9),true,(298171/1000000)⟩, ⟨areaIndex (0,2,8),true,(64953/200000)⟩,
   ⟨areaIndex (0,1,3),true,(291923/1000000)⟩, ⟨areaIndex (5,7,8),true,(96721/1000000)⟩, ⟨areaIndex (2,3,7),true,(36621/250000)⟩,
   ⟨areaIndex (3,7,9),true,(112171/1000000)⟩, ⟨areaIndex (0,3,8),true,(48441/500000)⟩, ⟨areaIndex (3,5,7),true,(117979/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(32257/250000)⟩, ⟨areaIndex (1,2,8),true,(176901/1000000)⟩, ⟨areaIndex (1,3,7),true,(105923/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[13, 54, 41],⟨areaIndex (1,3,4),true,(37143/125000)⟩⟩, .regular ⟨.polynomial 25,[46, 10, 37],⟨areaIndex (2,4,7),true,(78757/250000)⟩⟩,
   .regular ⟨.polynomial 26,[45, 11, 6],⟨areaIndex (2,5,8),true,(318749/1000000)⟩⟩, .regular ⟨.polynomial 27,[44, 42, 19],⟨areaIndex (3,4,5),true,(302747/1000000)⟩⟩,
   .support 28 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [46, 29] ⟨areaIndex (3,5,7),true,(119717/1000000)⟩, .regular ⟨.polynomial 29,[1],⟨areaIndex (2,3,5),false,(697253/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[53],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[40, 12, 77, 27, 75, 54, 3],⟨areaIndex (4,5,7),true,(180061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[41, 13, 78, 28, 73, 5, 47],⟨areaIndex (5,7,8),true,(58301/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[41, 7, 21, 29, 10, 57, 49],⟨areaIndex (3,7,9),true,(166383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[42, 55, 27, 12, 11, 58, 50],⟨areaIndex (3,8,9),true,(114663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[41, 46, 72, 28, 89, 11, 70],⟨areaIndex (1,2,8),true,(22321/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(22321/125000)⟩, ⟨areaIndex (3,8,9),true,(114663/1000000)⟩, ⟨areaIndex (3,7,9),true,(166383/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(58301/500000)⟩, ⟨areaIndex (4,5,7),true,(180061/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(697253/1000000)⟩, ⟨areaIndex (3,5,7),true,(119717/1000000)⟩, ⟨areaIndex (3,4,5),true,(302747/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(318749/1000000)⟩, ⟨areaIndex (2,4,7),true,(78757/250000)⟩, ⟨areaIndex (1,3,4),true,(37143/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,0,2, true⟩,[41, 57, 66, 0, 90, 44],⟨areaIndex (0,2,8),false,(329129/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[41, 5, 66, 68, 72, 28, 32],⟨areaIndex (2,7,9),true,(4669/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 9, 57, 19, 92, 17, 90],⟨areaIndex (0,1,7),true,(29883/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[9, 10, 58, 20, 65, 41],⟨areaIndex (2,4,7),false,(149043/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[10, 11, 59, 21, 9, 41],⟨areaIndex (3,4,7),false,(458399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[43, 9, 60, 15, 91, 90],⟨areaIndex (0,2,7),true,(106541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[2, 54, 27, 63, 92, 30],⟨areaIndex (0,4,8),true,(31847/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[3, 55, 28, 64, 66, 11],⟨areaIndex (4,5,8),true,(136349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[45, 0, 59, 61, 90, 32, 86],⟨areaIndex (0,7,8),true,(19543/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[46, 1, 60, 62, 20, 78],⟨areaIndex (1,3,8),true,(113553/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 58],⟨areaIndex (0,2,4),true,(139513/200000)⟩⟩, .regular ⟨.polynomial 32,[2, 59],⟨areaIndex (0,4,9),true,(139513/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(139513/200000)⟩, ⟨areaIndex (0,2,4),true,(139513/200000)⟩, ⟨areaIndex (1,3,8),true,(113553/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(19543/200000)⟩, ⟨areaIndex (4,5,8),true,(136349/1000000)⟩, ⟨areaIndex (0,4,8),true,(31847/250000)⟩,
   ⟨areaIndex (0,2,7),true,(106541/1000000)⟩, ⟨areaIndex (3,4,7),false,(458399/1000000)⟩, ⟨areaIndex (2,4,7),false,(149043/250000)⟩,
   ⟨areaIndex (0,1,7),true,(29883/250000)⟩, ⟨areaIndex (2,7,9),true,(4669/50000)⟩, ⟨areaIndex (0,2,8),false,(329129/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 33,[60, 15],⟨areaIndex (2,4,5),true,(179113/250000)⟩⟩, .regular ⟨.polynomial 34,[32, 6, 66],⟨areaIndex (0,3,4),true,(31727/100000)⟩⟩,
   .regular ⟨.polynomial 35,[96, 88, 16],⟨areaIndex (0,3,9),true,(352383/1000000)⟩⟩, .regular ⟨.polynomial 36,[15, 81, 72],⟨areaIndex (1,2,4),true,(45571/125000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 82, 69],⟨areaIndex (1,3,4),true,(299553/1000000)⟩⟩, .regular ⟨.polynomial 0,[70, 68, 9],⟨areaIndex (3,4,5),true,(322349/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[7, 9, 12, 11, 17],⟨areaIndex (0,4,7),true,(15521/125000)⟩⟩, .regular ⟨.polynomial 1,[109, 6, 104, 3, 63],⟨areaIndex (1,2,5),true,(57071/500000)⟩⟩,
   .regular ⟨.polynomial 2,[110, 47, 9, 91, 61],⟨areaIndex (0,2,9),true,(47489/500000)⟩⟩, .regular ⟨.polynomial 39,[65, 27, 106, 83, 8],⟨areaIndex (0,2,3),false,(420851/500000)⟩⟩,
   .regular ⟨.polynomial 3,[11, 77, 107, 32, 60],⟨areaIndex (0,2,7),true,(106917/1000000)⟩⟩, .regular ⟨.polynomial 4,[3, 50, 94, 10, 64],⟨areaIndex (2,5,9),true,(3119/31250)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(3119/31250)⟩, ⟨areaIndex (0,2,7),true,(106917/1000000)⟩, ⟨areaIndex (0,2,3),false,(420851/500000)⟩,
   ⟨areaIndex (0,2,9),true,(47489/500000)⟩, ⟨areaIndex (1,2,5),true,(57071/500000)⟩, ⟨areaIndex (0,4,7),true,(15521/125000)⟩,
   ⟨areaIndex (3,4,5),true,(322349/1000000)⟩, ⟨areaIndex (1,3,4),true,(299553/1000000)⟩, ⟨areaIndex (1,2,4),true,(45571/125000)⟩,
   ⟨areaIndex (0,3,9),true,(352383/1000000)⟩, ⟨areaIndex (0,3,4),true,(31727/100000)⟩, ⟨areaIndex (2,4,5),true,(179113/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[86, 0, 84, 11, 30],⟨areaIndex (2,4,9),true,(56313/500000)⟩⟩, .regular ⟨.polynomial 41,[14, 73, 6, 82, 21],⟨areaIndex (0,4,8),true,(64093/500000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 78, 1, 8, 62],⟨areaIndex (2,3,4),true,(60927/500000)⟩⟩, .regular ⟨.polynomial 43,[14, 75, 84, 31, 23],⟨areaIndex (4,5,8),true,(139851/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[111, 38, 106, 1, 110, 15, 72],⟨areaIndex (3,5,7),true,(60889/500000)⟩⟩, .regular ⟨.polynomial 11,[15, 84, 83, 114, 111, 16, 35],⟨areaIndex (0,4,7),true,(175091/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[13, 85, 84, 10, 97, 91, 68],⟨areaIndex (1,3,7),true,(55853/500000)⟩⟩, .regular ⟨.polynomial 44,[17, 29, 83, 8, 16, 41, 73],⟨areaIndex (2,3,7),true,(17111/100000)⟩⟩,
   .regular ⟨.polynomial 13,[16, 83, 89, 101, 98, 93, 69],⟨areaIndex (1,2,8),true,(95263/500000)⟩⟩, .regular ⟨.polynomial 14,[43, 84, 81, 94, 90, 4, 70],⟨areaIndex (2,7,8),true,(8487/62500)⟩⟩,
   .regular ⟨.polynomial 15,[21, 116, 114, 2, 119, 88, 78],⟨areaIndex (3,5,7),true,(4927/40000)⟩⟩, .regular ⟨.polynomial 16,[115, 36, 111, 88, 23, 86, 71],⟨areaIndex (0,3,8),true,(4983/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(4983/50000)⟩, ⟨areaIndex (3,5,7),true,(4927/40000)⟩, ⟨areaIndex (2,7,8),true,(8487/62500)⟩,
   ⟨areaIndex (1,2,8),true,(95263/500000)⟩, ⟨areaIndex (2,3,7),true,(17111/100000)⟩, ⟨areaIndex (1,3,7),true,(55853/500000)⟩,
   ⟨areaIndex (0,4,7),true,(175091/1000000)⟩, ⟨areaIndex (3,5,7),true,(60889/500000)⟩, ⟨areaIndex (4,5,8),true,(139851/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(60927/500000)⟩, ⟨areaIndex (0,4,8),true,(64093/500000)⟩, ⟨areaIndex (2,4,9),true,(56313/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 20,[33, 118, 5],⟨areaIndex (0,1,3),true,(162119/500000)⟩⟩, .regular ⟨.polynomial 21,[14, 28, 3],⟨areaIndex (0,2,8),true,(42553/125000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 104, 95],⟨areaIndex (1,2,4),true,(188263/500000)⟩⟩, .regular ⟨.polynomial 25,[96, 5, 87],⟨areaIndex (2,4,7),true,(5028/15625)⟩⟩,
   .regular ⟨.polynomial 26,[95, 6, 43],⟨areaIndex (2,5,8),true,(172697/500000)⟩⟩, .regular ⟨.polynomial 27,[94, 92, 13],⟨areaIndex (3,4,5),true,(325851/1000000)⟩⟩,
   .support 45 ⟨areaIndex (2,4,7), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [2, 37] ⟨areaIndex (2,3,7),true,(177599/1000000)⟩, .regular ⟨.polynomial 29,[1],⟨areaIndex (2,3,5),false,(674149/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[17],⟨areaIndex (2,4,5),false,(439073/500000)⟩⟩, .regular ⟨.polynomial 30,[32],⟨areaIndex (2,3,4),false,(70887/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[92, 113, 16, 43, 25, 117, 21],⟨areaIndex (2,7,9),true,(96129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[25, 4, 129, 24, 124, 6, 98],⟨areaIndex (5,7,8),true,(120887/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(120887/1000000)⟩, ⟨areaIndex (2,7,9),true,(96129/1000000)⟩, ⟨areaIndex (2,3,4),false,(70887/250000)⟩,
   ⟨areaIndex (2,4,5),false,(439073/500000)⟩, ⟨areaIndex (2,3,5),false,(674149/1000000)⟩, ⟨areaIndex (2,3,7),true,(177599/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(325851/1000000)⟩, ⟨areaIndex (2,5,8),true,(172697/500000)⟩, ⟨areaIndex (2,4,7),true,(5028/15625)⟩,
   ⟨areaIndex (1,2,4),true,(188263/500000)⟩, ⟨areaIndex (0,2,8),true,(42553/125000)⟩, ⟨areaIndex (0,1,3),true,(162119/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,0,9, true⟩,[92, 8, 18, 25, 27, 90],⟨areaIndex (0,7,9),false,(182343/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[93, 9, 19, 26, 34, 109, 101],⟨areaIndex (3,7,9),true,(37553/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[94, 107, 24, 12, 35, 110, 102],⟨areaIndex (3,8,9),true,(120387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[50, 17, 42, 28, 131, 38, 23],⟨areaIndex (4,5,7),true,(193157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 17, 107, 9, 142, 15, 140],⟨areaIndex (0,1,7),true,(124899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[9, 18, 108, 10, 26, 8],⟨areaIndex (2,4,7),false,(579747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[0, 102, 20, 111, 43, 24],⟨areaIndex (0,4,8),true,(69993/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,0,9, true⟩,[1, 103, 21, 112, 34, 97, 6],⟨areaIndex (0,8,9),false,(12819/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[2, 104, 22, 113, 43, 4],⟨areaIndex (4,5,8),true,(72957/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[94, 0, 108, 110, 139, 27, 135],⟨areaIndex (0,7,8),true,(106071/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 106],⟨areaIndex (0,2,4),true,(705921/1000000)⟩⟩, .regular ⟨.polynomial 32,[1, 107],⟨areaIndex (0,4,9),true,(705921/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(705921/1000000)⟩, ⟨areaIndex (0,2,4),true,(705921/1000000)⟩, ⟨areaIndex (0,7,8),true,(106071/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(72957/500000)⟩, ⟨areaIndex (0,8,9),false,(12819/20000)⟩, ⟨areaIndex (0,4,8),true,(69993/500000)⟩,
   ⟨areaIndex (2,4,7),false,(579747/1000000)⟩, ⟨areaIndex (0,1,7),true,(124899/1000000)⟩, ⟨areaIndex (4,5,7),true,(193157/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(120387/1000000)⟩, ⟨areaIndex (3,7,9),true,(37553/200000)⟩, ⟨areaIndex (0,7,9),false,(182343/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 33,[108, 12],⟨areaIndex (2,4,5),true,(720737/1000000)⟩⟩, .regular ⟨.polynomial 46,[8, 31, 128],⟨areaIndex (0,1,4),true,(39299/100000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 4, 125],⟨areaIndex (0,1,8),true,(32397/100000)⟩⟩, .regular ⟨.polynomial 34,[27, 8, 116],⟨areaIndex (0,3,4),true,(166323/500000)⟩⟩,
   .regular ⟨.polynomial 35,[146, 138, 14],⟨areaIndex (0,3,9),true,(74753/200000)⟩⟩, .regular ⟨.polynomial 0,[118, 116, 8],⟨areaIndex (3,4,5),true,(165957/500000)⟩⟩,
   .regular ⟨.polynomial 48,[156, 6, 4, 45, 110],⟨areaIndex (0,1,9),true,(58457/500000)⟩⟩, .regular ⟨.polynomial 49,[155, 7, 0, 147, 113],⟨areaIndex (0,5,9),true,(18931/200000)⟩⟩,
   .regular ⟨.polynomial 1,[158, 7, 153, 29, 112],⟨areaIndex (1,2,5),true,(57929/500000)⟩⟩, .regular ⟨.polynomial 2,[159, 44, 10, 140, 110],⟨areaIndex (0,2,9),true,(49107/500000)⟩⟩,
   .regular ⟨.polynomial 39,[114, 26, 155, 43, 9],⟨areaIndex (0,2,3),false,(202031/250000)⟩⟩, .regular ⟨.polynomial 3,[12, 126, 156, 31, 26],⟨areaIndex (0,2,7),true,(108839/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(108839/1000000)⟩, ⟨areaIndex (0,2,3),false,(202031/250000)⟩, ⟨areaIndex (0,2,9),true,(49107/500000)⟩,
   ⟨areaIndex (1,2,5),true,(57929/500000)⟩, ⟨areaIndex (0,5,9),true,(18931/200000)⟩, ⟨areaIndex (0,1,9),true,(58457/500000)⟩,
   ⟨areaIndex (3,4,5),true,(165957/500000)⟩, ⟨areaIndex (0,3,9),true,(74753/200000)⟩, ⟨areaIndex (0,3,4),true,(166323/500000)⟩,
   ⟨areaIndex (0,1,8),true,(32397/100000)⟩, ⟨areaIndex (0,1,4),true,(39299/100000)⟩, ⟨areaIndex (2,4,5),true,(720737/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 4,[3, 47, 143, 11, 113],⟨areaIndex (2,5,9),true,(51657/500000)⟩⟩, .regular ⟨.polynomial 40,[46, 0, 133, 12, 29],⟨areaIndex (2,4,9),true,(118101/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[15, 122, 44, 131, 20],⟨areaIndex (0,4,8),true,(141327/1000000)⟩⟩, .regular ⟨.polynomial 50,[0, 1, 15, 132, 119],⟨areaIndex (4,8,9),true,(93487/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[15, 128, 2, 10, 112],⟨areaIndex (2,3,4),true,(125753/1000000)⟩⟩, .regular ⟨.polynomial 43,[16, 125, 134, 25, 23],⟨areaIndex (4,5,8),true,(73301/500000)⟩⟩,
   .regular ⟨.polynomial 9,[161, 38, 156, 1, 160, 17, 122],⟨areaIndex (3,5,7),true,(30839/250000)⟩⟩, .regular ⟨.polynomial 11,[15, 134, 133, 164, 161, 18, 35],⟨areaIndex (0,4,7),true,(45951/250000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 33, 132, 8, 15, 40, 122],⟨areaIndex (2,3,7),true,(18451/100000)⟩⟩, .regular ⟨.polynomial 13,[42, 132, 138, 150, 147, 142, 118],⟨areaIndex (1,2,8),true,(19243/100000)⟩⟩,
   .regular ⟨.polynomial 14,[42, 133, 130, 143, 139, 3, 119],⟨areaIndex (2,7,8),true,(137121/1000000)⟩⟩, .regular ⟨.polynomial 15,[22, 165, 163, 2, 168, 137, 127],⟨areaIndex (3,5,7),true,(62521/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(62521/500000)⟩, ⟨areaIndex (2,7,8),true,(137121/1000000)⟩, ⟨areaIndex (1,2,8),true,(19243/100000)⟩,
   ⟨areaIndex (2,3,7),true,(18451/100000)⟩, ⟨areaIndex (0,4,7),true,(45951/250000)⟩, ⟨areaIndex (3,5,7),true,(30839/250000)⟩,
   ⟨areaIndex (4,5,8),true,(73301/500000)⟩, ⟨areaIndex (2,3,4),true,(125753/1000000)⟩, ⟨areaIndex (4,8,9),true,(93487/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(141327/1000000)⟩, ⟨areaIndex (2,4,9),true,(118101/1000000)⟩, ⟨areaIndex (2,5,9),true,(51657/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 16,[164, 33, 16, 137, 24, 135, 120],⟨areaIndex (0,3,8),true,(6337/62500)⟩⟩, .regular ⟨.polynomial 51,[137, 2, 11, 135, 145, 133, 39],⟨areaIndex (7,8,9),true,(28553/250000)⟩⟩,
   .regular ⟨.polynomial 52,[130, 11, 143],⟨areaIndex (0,2,8),false,(646453/1000000)⟩⟩, .regular ⟨.polynomial 21,[15, 29, 4],⟨areaIndex (0,2,8),true,(352031/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[8, 130, 162],⟨areaIndex (4,7,9),false,(603217/1000000)⟩⟩, .regular ⟨.polynomial 54,[31, 163, 3],⟨areaIndex (0,8,9),true,(313283/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 156, 147],⟨areaIndex (1,2,4),true,(37843/100000)⟩⟩, .regular ⟨.polynomial 25,[148, 8, 139],⟨areaIndex (2,4,7),true,(323121/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[147, 9, 44],⟨areaIndex (2,5,8),true,(10969/31250)⟩⟩, .regular ⟨.polynomial 27,[146, 144, 15],⟨areaIndex (3,4,5),true,(166301/500000)⟩⟩,
   .support 55 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [31, 38] ⟨areaIndex (0,1,9),true,(120989/1000000)⟩, .regular ⟨.polynomial 29,[1],⟨areaIndex (2,3,5),false,(333699/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(333699/500000)⟩, ⟨areaIndex (0,1,9),true,(120989/1000000)⟩, ⟨areaIndex (3,4,5),true,(166301/500000)⟩,
   ⟨areaIndex (2,5,8),true,(10969/31250)⟩, ⟨areaIndex (2,4,7),true,(323121/1000000)⟩, ⟨areaIndex (1,2,4),true,(37843/100000)⟩,
   ⟨areaIndex (0,8,9),true,(313283/1000000)⟩, ⟨areaIndex (4,7,9),false,(603217/1000000)⟩, ⟨areaIndex (0,2,8),true,(352031/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(646453/1000000)⟩, ⟨areaIndex (7,8,9),true,(28553/250000)⟩, ⟨areaIndex (0,3,8),true,(6337/62500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 30,[19],⟨areaIndex (2,4,5),false,(874247/1000000)⟩⟩, .regular ⟨.polynomial 30,[36],⟨areaIndex (2,3,4),false,(279263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[144, 165, 18, 45, 28, 169, 24],⟨areaIndex (2,7,9),true,(97477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[28, 18, 181, 27, 176, 6, 150],⟨areaIndex (5,7,8),true,(122691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[144, 8, 20, 28, 35, 160, 152],⟨areaIndex (3,7,9),true,(49/250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[145, 158, 26, 13, 31, 143],⟨areaIndex (0,8,9),false,(630137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[146, 159, 27, 14, 187, 5],⟨areaIndex (2,5,8),false,(631839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[147, 160, 28, 15, 38, 163, 155],⟨areaIndex (3,8,9),true,(24529/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[17, 21, 46, 32, 184, 43, 26],⟨areaIndex (4,5,7),true,(6407/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[147, 29, 15, 30, 195, 14, 176],⟨areaIndex (1,2,8),true,(194611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[10, 22, 161, 25, 29, 9],⟨areaIndex (2,4,7),false,(17847/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[0, 155, 24, 164, 48, 27],⟨areaIndex (0,4,8),true,(28977/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(28977/200000)⟩, ⟨areaIndex (2,4,7),false,(17847/31250)⟩, ⟨areaIndex (1,2,8),true,(194611/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(6407/31250)⟩, ⟨areaIndex (3,8,9),true,(24529/200000)⟩, ⟨areaIndex (2,5,8),false,(631839/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(630137/1000000)⟩, ⟨areaIndex (3,7,9),true,(49/250)⟩, ⟨areaIndex (5,7,8),true,(122691/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(97477/1000000)⟩, ⟨areaIndex (2,3,4),false,(279263/1000000)⟩, ⟨areaIndex (2,4,5),false,(874247/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[1, 156, 25, 165, 47, 3],⟨areaIndex (4,5,8),true,(150753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[6, 9, 26, 164, 199, 197, 46],⟨areaIndex (0,1,7),true,(31749/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[147, 1, 161, 163, 192, 30, 188],⟨areaIndex (0,7,8),true,(107459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[22, 25, 35, 159, 191, 189, 43],⟨areaIndex (0,5,8),true,(18651/200000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 160],⟨areaIndex (0,2,4),true,(707309/1000000)⟩⟩, .regular ⟨.polynomial 32,[2, 161],⟨areaIndex (0,4,9),true,(707309/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[162, 14],⟨areaIndex (2,4,5),true,(722541/1000000)⟩⟩, .regular ⟨.polynomial 47,[5, 4, 178],⟨areaIndex (0,1,8),true,(65491/200000)⟩⟩,
   .regular ⟨.polynomial 34,[31, 8, 169],⟨areaIndex (0,3,4),true,(339277/1000000)⟩⟩, .regular ⟨.polynomial 35,[199, 191, 16],⟨areaIndex (0,3,9),true,(191/500)⟩⟩,
   .regular ⟨.polynomial 36,[12, 184, 175],⟨areaIndex (1,2,4),true,(380611/1000000)⟩⟩, .regular ⟨.polynomial 0,[172, 170, 10],⟨areaIndex (3,4,5),true,(336753/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(336753/1000000)⟩, ⟨areaIndex (1,2,4),true,(380611/1000000)⟩, ⟨areaIndex (0,3,9),true,(191/500)⟩,
   ⟨areaIndex (0,3,4),true,(339277/1000000)⟩, ⟨areaIndex (0,1,8),true,(65491/200000)⟩, ⟨areaIndex (2,4,5),true,(722541/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(707309/1000000)⟩, ⟨areaIndex (0,2,4),true,(707309/1000000)⟩, ⟨areaIndex (0,5,8),true,(18651/200000)⟩,
   ⟨areaIndex (0,7,8),true,(107459/1000000)⟩, ⟨areaIndex (0,1,7),true,(31749/250000)⟩, ⟨areaIndex (4,5,8),true,(150753/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 49,[208, 6, 25, 200, 166],⟨areaIndex (0,5,9),true,(23821/250000)⟩⟩, .regular ⟨.polynomial 1,[211, 6, 206, 2, 165],⟨areaIndex (1,2,5),true,(116479/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[212, 48, 9, 193, 163],⟨areaIndex (0,2,9),true,(49519/500000)⟩⟩, .regular ⟨.polynomial 39,[167, 27, 208, 46, 8],⟨areaIndex (0,2,3),false,(6379/8000)⟩⟩,
   .regular ⟨.polynomial 3,[11, 179, 209, 32, 27],⟨areaIndex (0,2,7),true,(54807/500000)⟩⟩, .regular ⟨.polynomial 4,[3, 51, 196, 10, 166],⟨areaIndex (2,5,9),true,(104443/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[49, 0, 186, 11, 30],⟨areaIndex (2,4,9),true,(120363/1000000)⟩⟩, .regular ⟨.polynomial 41,[14, 175, 47, 184, 20],⟨areaIndex (0,4,8),true,(145111/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[0, 1, 14, 185, 172],⟨areaIndex (4,8,9),true,(94513/1000000)⟩⟩, .regular ⟨.polynomial 42,[14, 181, 2, 9, 165],⟨areaIndex (2,3,4),true,(12753/100000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 178, 187, 25, 23],⟨areaIndex (4,5,8),true,(75523/500000)⟩⟩, .regular ⟨.polynomial 11,[14, 186, 185, 216, 213, 16, 35],⟨areaIndex (0,4,7),true,(186839/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(186839/1000000)⟩, ⟨areaIndex (4,5,8),true,(75523/500000)⟩, ⟨areaIndex (2,3,4),true,(12753/100000)⟩,
   ⟨areaIndex (4,8,9),true,(94513/1000000)⟩, ⟨areaIndex (0,4,8),true,(145111/1000000)⟩, ⟨areaIndex (2,4,9),true,(120363/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(104443/1000000)⟩, ⟨areaIndex (0,2,7),true,(54807/500000)⟩, ⟨areaIndex (0,2,3),false,(6379/8000)⟩,
   ⟨areaIndex (0,2,9),true,(49519/500000)⟩, ⟨areaIndex (1,2,5),true,(116479/1000000)⟩, ⟨areaIndex (0,5,9),true,(23821/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 44,[15, 33, 184, 7, 14, 40, 174],⟨areaIndex (2,3,7),true,(7577/40000)⟩⟩, .regular ⟨.polynomial 14,[41, 184, 181, 194, 190, 49, 170],⟨areaIndex (2,7,8),true,(137601/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[19, 216, 214, 1, 219, 188, 178],⟨areaIndex (3,5,7),true,(125751/1000000)⟩⟩, .regular ⟨.polynomial 16,[215, 31, 14, 188, 21, 186, 171],⟨areaIndex (0,3,8),true,(101863/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[188, 2, 9, 186, 196, 184, 38],⟨areaIndex (7,8,9),true,(116877/1000000)⟩⟩, .regular ⟨.polynomial 52,[181, 9, 194],⟨areaIndex (0,2,8),false,(642669/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 27, 4],⟨areaIndex (0,2,8),true,(177337/500000)⟩⟩, .regular ⟨.polynomial 53,[7, 181, 213],⟨areaIndex (4,7,9),false,(300091/500000)⟩⟩,
   .regular ⟨.polynomial 54,[29, 214, 3],⟨areaIndex (0,8,9),true,(39667/125000)⟩⟩, .regular ⟨.polynomial 25,[198, 7, 189],⟨areaIndex (2,4,7),true,(323601/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[197, 8, 42],⟨areaIndex (2,5,8),true,(88323/250000)⟩⟩, .regular ⟨.polynomial 27,[196, 194, 12],⟨areaIndex (3,4,5),true,(168523/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(168523/500000)⟩, ⟨areaIndex (2,5,8),true,(88323/250000)⟩, ⟨areaIndex (2,4,7),true,(323601/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(39667/125000)⟩, ⟨areaIndex (4,7,9),false,(300091/500000)⟩, ⟨areaIndex (0,2,8),true,(177337/500000)⟩,
   ⟨areaIndex (0,2,8),false,(642669/1000000)⟩, ⟨areaIndex (7,8,9),true,(116877/1000000)⟩, ⟨areaIndex (0,3,8),true,(101863/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(125751/1000000)⟩, ⟨areaIndex (2,7,8),true,(137601/1000000)⟩, ⟨areaIndex (2,3,7),true,(7577/40000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.support 55 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [28, 42] ⟨areaIndex (0,1,9),true,(15719/125000)⟩, .regular ⟨.polynomial 29,[1],⟨areaIndex (2,3,5),false,(331477/500000)⟩⟩,
   .regular ⟨.polynomial 30,[16],⟨areaIndex (2,4,5),false,(87247/100000)⟩⟩, .regular ⟨.polynomial 30,[32],⟨areaIndex (2,3,4),false,(277459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[194, 215, 16, 38, 25, 219, 21],⟨areaIndex (2,7,9),true,(12249/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[25, 16, 231, 24, 37, 6, 200],⟨areaIndex (5,7,8),true,(123419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[194, 8, 18, 25, 32, 210, 202],⟨areaIndex (3,7,9),true,(199179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[195, 208, 23, 12, 28, 193],⟨areaIndex (0,8,9),false,(625799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[196, 209, 24, 13, 237, 5],⟨areaIndex (2,5,8),false,(313393/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[197, 210, 25, 14, 35, 213, 205],⟨areaIndex (3,8,9),true,(61757/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[16, 20, 43, 29, 234, 39, 23],⟨areaIndex (4,5,7),true,(52041/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[197, 26, 14, 27, 245, 36, 226],⟨areaIndex (1,2,8),true,(24589/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(24589/125000)⟩, ⟨areaIndex (4,5,7),true,(52041/250000)⟩, ⟨areaIndex (3,8,9),true,(61757/500000)⟩,
   ⟨areaIndex (2,5,8),false,(313393/500000)⟩, ⟨areaIndex (0,8,9),false,(625799/1000000)⟩, ⟨areaIndex (3,7,9),true,(199179/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(123419/1000000)⟩, ⟨areaIndex (2,7,9),true,(12249/125000)⟩, ⟨areaIndex (2,3,4),false,(277459/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(87247/100000)⟩, ⟨areaIndex (2,3,5),false,(331477/500000)⟩, ⟨areaIndex (0,1,9),true,(15719/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[10, 21, 211, 23, 26, 9],⟨areaIndex (2,4,7),false,(566697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[0, 205, 23, 214, 44, 25],⟨areaIndex (0,4,8),true,(146737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[1, 206, 24, 215, 43, 3],⟨areaIndex (4,5,8),true,(4773/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[6, 9, 25, 214, 249, 247, 43],⟨areaIndex (0,1,7),true,(127787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[197, 1, 211, 213, 242, 28, 238],⟨areaIndex (0,7,8),true,(53971/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[21, 24, 32, 209, 241, 239, 40],⟨areaIndex (0,5,8),true,(93353/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 210],⟨areaIndex (0,2,4),true,(44237/62500)⟩⟩, .regular ⟨.polynomial 32,[2, 211],⟨areaIndex (0,4,9),true,(44237/62500)⟩⟩,
   .regular ⟨.polynomial 33,[212, 14],⟨areaIndex (2,4,5),true,(723269/1000000)⟩⟩, .regular ⟨.polynomial 47,[5, 4, 228],⟨areaIndex (0,1,8),true,(328729/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[30, 8, 219],⟨areaIndex (0,3,4),true,(427/1250)⟩⟩, .regular ⟨.polynomial 35,[249, 241, 16],⟨areaIndex (0,3,9),true,(385179/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(385179/1000000)⟩, ⟨areaIndex (0,3,4),true,(427/1250)⟩, ⟨areaIndex (0,1,8),true,(328729/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(723269/1000000)⟩, ⟨areaIndex (0,4,9),true,(44237/62500)⟩, ⟨areaIndex (0,2,4),true,(44237/62500)⟩,
   ⟨areaIndex (0,5,8),true,(93353/1000000)⟩, ⟨areaIndex (0,7,8),true,(53971/500000)⟩, ⟨areaIndex (0,1,7),true,(127787/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(4773/31250)⟩, ⟨areaIndex (0,4,8),true,(146737/1000000)⟩, ⟨areaIndex (2,4,7),false,(566697/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 36,[12, 234, 225],⟨areaIndex (1,2,4),true,(47839/125000)⟩⟩, .regular ⟨.polynomial 0,[222, 220, 10],⟨areaIndex (3,4,5),true,(21171/62500)⟩⟩,
   .regular ⟨.polynomial 49,[258, 6, 25, 250, 216],⟨areaIndex (0,5,9),true,(95887/1000000)⟩⟩, .regular ⟨.polynomial 1,[261, 6, 256, 2, 215],⟨areaIndex (1,2,5),true,(58389/500000)⟩⟩,
   .regular ⟨.polynomial 2,[262, 45, 9, 243, 213],⟨areaIndex (0,2,9),true,(99367/1000000)⟩⟩, .regular ⟨.polynomial 39,[217, 27, 258, 43, 8],⟨areaIndex (0,2,3),false,(197733/250000)⟩⟩,
   .regular ⟨.polynomial 3,[11, 229, 259, 32, 27],⟨areaIndex (0,2,7),true,(5497/50000)⟩⟩, .regular ⟨.polynomial 4,[3, 48, 246, 10, 216],⟨areaIndex (2,5,9),true,(104917/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[46, 0, 236, 11, 30],⟨areaIndex (2,4,9),true,(121643/1000000)⟩⟩, .regular ⟨.polynomial 41,[14, 225, 45, 234, 20],⟨areaIndex (0,4,8),true,(2294/15625)⟩⟩,
   .regular ⟨.polynomial 50,[0, 1, 14, 235, 222],⟨areaIndex (4,8,9),true,(95011/1000000)⟩⟩, .regular ⟨.polynomial 42,[14, 231, 2, 9, 215],⟨areaIndex (2,3,4),true,(64203/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(64203/500000)⟩, ⟨areaIndex (4,8,9),true,(95011/1000000)⟩, ⟨areaIndex (0,4,8),true,(2294/15625)⟩,
   ⟨areaIndex (2,4,9),true,(121643/1000000)⟩, ⟨areaIndex (2,5,9),true,(104917/1000000)⟩, ⟨areaIndex (0,2,7),true,(5497/50000)⟩,
   ⟨areaIndex (0,2,3),false,(197733/250000)⟩, ⟨areaIndex (0,2,9),true,(99367/1000000)⟩, ⟨areaIndex (1,2,5),true,(58389/500000)⟩,
   ⟨areaIndex (0,5,9),true,(95887/1000000)⟩, ⟨areaIndex (3,4,5),true,(21171/62500)⟩, ⟨areaIndex (1,2,4),true,(47839/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 43,[15, 228, 237, 25, 23],⟨areaIndex (4,5,8),true,(19107/125000)⟩⟩, .regular ⟨.polynomial 11,[14, 236, 235, 266, 263, 16, 35],⟨areaIndex (0,4,7),true,(188519/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 33, 234, 7, 14, 40, 224],⟨areaIndex (2,3,7),true,(95647/500000)⟩⟩, .regular ⟨.polynomial 14,[41, 234, 231, 244, 240, 48, 220],⟨areaIndex (2,7,8),true,(13779/100000)⟩⟩,
   .regular ⟨.polynomial 15,[19, 266, 264, 1, 269, 238, 228],⟨areaIndex (3,5,7),true,(63013/500000)⟩⟩, .regular ⟨.polynomial 16,[265, 31, 14, 238, 21, 236, 221],⟨areaIndex (0,3,8),true,(51039/500000)⟩⟩,
   .regular ⟨.polynomial 51,[238, 2, 9, 236, 246, 234, 38],⟨areaIndex (7,8,9),true,(11813/100000)⟩⟩, .regular ⟨.polynomial 52,[231, 9, 244],⟨areaIndex (0,2,8),false,(160241/250000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 27, 4],⟨areaIndex (0,2,8),true,(44459/125000)⟩⟩, .regular ⟨.polynomial 53,[7, 231, 263],⟨areaIndex (4,7,9),false,(299251/500000)⟩⟩,
   .regular ⟨.polynomial 54,[29, 264, 3],⟨areaIndex (0,8,9),true,(9971/31250)⟩⟩, .regular ⟨.polynomial 25,[248, 7, 239],⟨areaIndex (2,4,7),true,(32379/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(32379/100000)⟩, ⟨areaIndex (0,8,9),true,(9971/31250)⟩, ⟨areaIndex (4,7,9),false,(299251/500000)⟩,
   ⟨areaIndex (0,2,8),true,(44459/125000)⟩, ⟨areaIndex (0,2,8),false,(160241/250000)⟩, ⟨areaIndex (7,8,9),true,(11813/100000)⟩,
   ⟨areaIndex (0,3,8),true,(51039/500000)⟩, ⟨areaIndex (3,5,7),true,(63013/500000)⟩, ⟨areaIndex (2,7,8),true,(13779/100000)⟩,
   ⟨areaIndex (2,3,7),true,(95647/500000)⟩, ⟨areaIndex (0,4,7),true,(188519/1000000)⟩, ⟨areaIndex (4,5,8),true,(19107/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 26,[247, 8, 42],⟨areaIndex (2,5,8),true,(354209/1000000)⟩⟩, .regular ⟨.polynomial 27,[246, 244, 12],⟨areaIndex (3,4,5),true,(42357/125000)⟩⟩,
   .support 55 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [28, 42] ⟨areaIndex (0,1,9),true,(25527/200000)⟩, .regular ⟨.polynomial 29,[1],⟨areaIndex (2,3,5),false,(82643/125000)⟩⟩,
   .regular ⟨.polynomial 30,[16],⟨areaIndex (2,4,5),false,(435797/500000)⟩⟩, .regular ⟨.polynomial 30,[32],⟨areaIndex (2,3,4),false,(276731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[244, 265, 16, 38, 25, 269, 21],⟨areaIndex (2,7,9),true,(98259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[25, 16, 281, 24, 37, 6, 250],⟨areaIndex (5,7,8),true,(123799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[244, 8, 18, 25, 32, 260, 252],⟨areaIndex (3,7,9),true,(20041/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[245, 258, 23, 12, 28, 243],⟨areaIndex (0,8,9),false,(623849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[246, 259, 24, 13, 287, 5],⟨areaIndex (2,5,8),false,(31223/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[247, 260, 25, 14, 35, 263, 255],⟨areaIndex (3,8,9),true,(2477/20000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(2477/20000)⟩, ⟨areaIndex (2,5,8),false,(31223/50000)⟩, ⟨areaIndex (0,8,9),false,(623849/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(20041/100000)⟩, ⟨areaIndex (5,7,8),true,(123799/1000000)⟩, ⟨areaIndex (2,7,9),true,(98259/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(276731/1000000)⟩, ⟨areaIndex (2,4,5),false,(435797/500000)⟩, ⟨areaIndex (2,3,5),false,(82643/125000)⟩,
   ⟨areaIndex (0,1,9),true,(25527/200000)⟩, ⟨areaIndex (3,4,5),true,(42357/125000)⟩, ⟨areaIndex (2,5,8),true,(354209/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[16, 20, 43, 29, 284, 39, 23],⟨areaIndex (4,5,7),true,(209407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[247, 26, 14, 27, 295, 36, 276],⟨areaIndex (1,2,8),true,(198041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[10, 21, 261, 23, 26, 9],⟨areaIndex (2,4,7),false,(141197/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[10, 2, 262, 15, 251, 287],⟨areaIndex (0,4,7),false,(425049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[1, 256, 24, 265, 45, 26],⟨areaIndex (0,4,8),true,(147589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[2, 257, 25, 266, 44, 4],⟨areaIndex (4,5,8),true,(153577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[7, 10, 26, 265, 300, 298, 44],⟨areaIndex (0,1,7),true,(64053/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[248, 1, 262, 264, 293, 29, 289],⟨areaIndex (0,7,8),true,(10821/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[22, 25, 33, 260, 292, 290, 41],⟨areaIndex (0,5,8),true,(11681/125000)⟩⟩, .regular ⟨.polynomial 31,[1, 261],⟨areaIndex (0,2,4),true,(35403/50000)⟩⟩,
   .regular ⟨.polynomial 32,[2, 262],⟨areaIndex (0,4,9),true,(35403/50000)⟩⟩, .regular ⟨.polynomial 33,[263, 15],⟨areaIndex (2,4,5),true,(723649/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(723649/1000000)⟩, ⟨areaIndex (0,4,9),true,(35403/50000)⟩, ⟨areaIndex (0,2,4),true,(35403/50000)⟩,
   ⟨areaIndex (0,5,8),true,(11681/125000)⟩, ⟨areaIndex (0,7,8),true,(10821/100000)⟩, ⟨areaIndex (0,1,7),true,(64053/500000)⟩,
   ⟨areaIndex (4,5,8),true,(153577/1000000)⟩, ⟨areaIndex (0,4,8),true,(147589/1000000)⟩, ⟨areaIndex (0,4,7),false,(425049/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(141197/250000)⟩, ⟨areaIndex (1,2,8),true,(198041/1000000)⟩, ⟨areaIndex (4,5,7),true,(209407/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 47,[5, 4, 279],⟨areaIndex (0,1,8),true,(82329/250000)⟩⟩, .regular ⟨.polynomial 34,[31, 8, 270],⟨areaIndex (0,3,4),true,(342667/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[300, 292, 17],⟨areaIndex (0,3,9),true,(38641/100000)⟩⟩, .regular ⟨.polynomial 36,[13, 285, 276],⟨areaIndex (1,2,4),true,(384041/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[273, 271, 10],⟨areaIndex (3,4,5),true,(339577/1000000)⟩⟩, .regular ⟨.polynomial 49,[309, 6, 26, 301, 267],⟨areaIndex (0,5,9),true,(19227/200000)⟩⟩,
   .regular ⟨.polynomial 56,[4, 300, 304, 302, 14],⟨areaIndex (0,3,5),true,(95323/1000000)⟩⟩, .regular ⟨.polynomial 1,[313, 7, 308, 3, 267],⟨areaIndex (1,2,5),true,(116959/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[314, 47, 10, 295, 265],⟨areaIndex (0,2,9),true,(99553/1000000)⟩⟩, .regular ⟨.polynomial 39,[269, 29, 310, 45, 9],⟨areaIndex (0,2,3),false,(788201/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[12, 281, 311, 34, 29],⟨areaIndex (0,2,7),true,(110099/1000000)⟩⟩, .regular ⟨.polynomial 4,[3, 50, 298, 11, 268],⟨areaIndex (2,5,9),true,(3287/31250)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(3287/31250)⟩, ⟨areaIndex (0,2,7),true,(110099/1000000)⟩, ⟨areaIndex (0,2,3),false,(788201/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(99553/1000000)⟩, ⟨areaIndex (1,2,5),true,(116959/1000000)⟩, ⟨areaIndex (0,3,5),true,(95323/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(19227/200000)⟩, ⟨areaIndex (3,4,5),true,(339577/1000000)⟩, ⟨areaIndex (1,2,4),true,(384041/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(38641/100000)⟩, ⟨areaIndex (0,3,4),true,(342667/1000000)⟩, ⟨areaIndex (0,1,8),true,(82329/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 40,[48, 0, 288, 12, 32],⟨areaIndex (2,4,9),true,(6111/50000)⟩⟩, .regular ⟨.polynomial 41,[15, 277, 47, 286, 22],⟨areaIndex (0,4,8),true,(147633/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[0, 1, 15, 287, 274],⟨areaIndex (4,8,9),true,(5953/62500)⟩⟩, .regular ⟨.polynomial 42,[15, 283, 2, 10, 267],⟨areaIndex (2,3,4),true,(161/1250)⟩⟩,
   .regular ⟨.polynomial 43,[16, 280, 289, 27, 25],⟨areaIndex (4,5,8),true,(3841/25000)⟩⟩, .regular ⟨.polynomial 11,[15, 288, 287, 318, 315, 17, 37],⟨areaIndex (0,4,7),true,(189239/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 35, 286, 7, 15, 42, 276],⟨areaIndex (2,3,7),true,(192069/1000000)⟩⟩, .regular ⟨.polynomial 14,[43, 286, 283, 296, 292, 50, 272],⟨areaIndex (2,7,8),true,(17233/125000)⟩⟩,
   .regular ⟨.polynomial 15,[20, 318, 316, 1, 321, 290, 280],⟨areaIndex (3,5,7),true,(31537/250000)⟩⟩, .regular ⟨.polynomial 16,[317, 33, 15, 290, 22, 288, 273],⟨areaIndex (0,3,8),true,(25543/250000)⟩⟩,
   .regular ⟨.polynomial 51,[290, 2, 9, 288, 298, 286, 40],⟨areaIndex (7,8,9),true,(118659/1000000)⟩⟩, .regular ⟨.polynomial 52,[283, 9, 296],⟨areaIndex (0,2,8),false,(640147/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(640147/1000000)⟩, ⟨areaIndex (7,8,9),true,(118659/1000000)⟩, ⟨areaIndex (0,3,8),true,(25543/250000)⟩,
   ⟨areaIndex (3,5,7),true,(31537/250000)⟩, ⟨areaIndex (2,7,8),true,(17233/125000)⟩, ⟨areaIndex (2,3,7),true,(192069/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(189239/1000000)⟩, ⟨areaIndex (4,5,8),true,(3841/25000)⟩, ⟨areaIndex (2,3,4),true,(161/1250)⟩,
   ⟨areaIndex (4,8,9),true,(5953/62500)⟩, ⟨areaIndex (0,4,8),true,(147633/1000000)⟩, ⟨areaIndex (2,4,9),true,(6111/50000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 21,[13, 28, 4],⟨areaIndex (0,2,8),true,(356173/1000000)⟩⟩, .regular ⟨.polynomial 54,[29, 315, 2],⟨areaIndex (0,8,9),true,(319869/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[299, 6, 290],⟨areaIndex (2,4,7),true,(40483/125000)⟩⟩, .regular ⟨.polynomial 26,[298, 7, 43],⟨areaIndex (2,5,8),true,(354663/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[297, 295, 11],⟨areaIndex (3,4,5),true,(8491/25000)⟩⟩, .support 55 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [28, 43] ⟨areaIndex (0,1,9),true,(128491/1000000)⟩,
   .regular ⟨.polynomial 29,[1],⟨areaIndex (2,3,5),false,(16509/25000)⟩⟩, .regular ⟨.polynomial 30,[15],⟨areaIndex (2,4,5),false,(1089/1250)⟩⟩,
   .regular ⟨.polynomial 30,[32],⟨areaIndex (2,3,4),false,(276351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[295, 316, 15, 38, 24, 320, 20],⟨areaIndex (2,7,9),true,(6149/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[24, 15, 332, 23, 37, 6, 301],⟨areaIndex (5,7,8),true,(61991/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[295, 8, 17, 24, 32, 311, 303],⟨areaIndex (3,7,9),true,(200887/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(200887/1000000)⟩, ⟨areaIndex (5,7,8),true,(61991/500000)⟩, ⟨areaIndex (2,7,9),true,(6149/62500)⟩,
   ⟨areaIndex (2,3,4),false,(276351/1000000)⟩, ⟨areaIndex (2,4,5),false,(1089/1250)⟩, ⟨areaIndex (2,3,5),false,(16509/25000)⟩,
   ⟨areaIndex (0,1,9),true,(128491/1000000)⟩, ⟨areaIndex (3,4,5),true,(8491/25000)⟩, ⟨areaIndex (2,5,8),true,(354663/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(40483/125000)⟩, ⟨areaIndex (0,8,9),true,(319869/1000000)⟩, ⟨areaIndex (0,2,8),true,(356173/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[296, 309, 22, 11, 27, 294],⟨areaIndex (0,8,9),false,(622909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[297, 310, 23, 12, 338, 5],⟨areaIndex (2,5,8),false,(124673/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[298, 311, 24, 13, 35, 314, 306],⟨areaIndex (3,8,9),true,(6199/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[15, 19, 43, 28, 335, 39, 22],⟨areaIndex (4,5,7),true,(210033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[298, 25, 14, 26, 346, 36, 327],⟨areaIndex (1,2,8),true,(198787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[10, 20, 312, 22, 25, 9],⟨areaIndex (2,4,7),false,(70493/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[11, 21, 313, 23, 9, 295],⟨areaIndex (3,4,7),false,(6922/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[11, 3, 314, 16, 303, 339],⟨areaIndex (0,4,7),false,(10619/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[2, 308, 24, 317, 46, 26],⟨areaIndex (0,4,8),true,(147973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[3, 309, 25, 318, 45, 5],⟨areaIndex (4,5,8),true,(153973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 11, 26, 317, 352, 350, 45],⟨areaIndex (0,1,7),true,(2004/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[300, 1, 314, 316, 345, 29, 341],⟨areaIndex (0,7,8),true,(27081/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(27081/250000)⟩, ⟨areaIndex (0,1,7),true,(2004/15625)⟩, ⟨areaIndex (4,5,8),true,(153973/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(147973/1000000)⟩, ⟨areaIndex (0,4,7),false,(10619/25000)⟩, ⟨areaIndex (3,4,7),false,(6922/15625)⟩,
   ⟨areaIndex (2,4,7),false,(70493/125000)⟩, ⟨areaIndex (1,2,8),true,(198787/1000000)⟩, ⟨areaIndex (4,5,7),true,(210033/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(6199/50000)⟩, ⟨areaIndex (2,5,8),false,(124673/200000)⟩, ⟨areaIndex (0,8,9),false,(622909/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[5, 312, 314, 317, 41, 344, 342],⟨areaIndex (0,5,8),true,(93487/1000000)⟩⟩, .regular ⟨.polynomial 31,[1, 313],⟨areaIndex (0,2,4),true,(354087/500000)⟩⟩,
   .regular ⟨.polynomial 32,[2, 314],⟨areaIndex (0,4,9),true,(354087/500000)⟩⟩, .regular ⟨.polynomial 33,[315, 16],⟨areaIndex (2,4,5),true,(90479/125000)⟩⟩,
   .regular ⟨.polynomial 47,[5, 4, 331],⟨areaIndex (0,1,8),true,(16479/50000)⟩⟩, .regular ⟨.polynomial 34,[31, 8, 322],⟨areaIndex (0,3,4),true,(68629/200000)⟩⟩,
   .regular ⟨.polynomial 35,[352, 344, 18],⟨areaIndex (0,3,9),true,(386887/1000000)⟩⟩, .regular ⟨.polynomial 36,[14, 337, 328],⟨areaIndex (1,2,4),true,(384787/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[325, 323, 10],⟨areaIndex (3,4,5),true,(339973/1000000)⟩⟩, .regular ⟨.polynomial 49,[361, 6, 27, 353, 319],⟨areaIndex (0,5,9),true,(48123/500000)⟩⟩,
   .regular ⟨.polynomial 56,[4, 352, 356, 354, 14],⟨areaIndex (0,3,5),true,(23873/250000)⟩⟩, .regular ⟨.polynomial 1,[365, 7, 360, 3, 319],⟨areaIndex (1,2,5),true,(117057/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(117057/1000000)⟩, ⟨areaIndex (0,3,5),true,(23873/250000)⟩, ⟨areaIndex (0,5,9),true,(48123/500000)⟩,
   ⟨areaIndex (3,4,5),true,(339973/1000000)⟩, ⟨areaIndex (1,2,4),true,(384787/1000000)⟩, ⟨areaIndex (0,3,9),true,(386887/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(68629/200000)⟩, ⟨areaIndex (0,1,8),true,(16479/50000)⟩, ⟨areaIndex (2,4,5),true,(90479/125000)⟩,
   ⟨areaIndex (0,4,9),true,(354087/500000)⟩, ⟨areaIndex (0,2,4),true,(354087/500000)⟩, ⟨areaIndex (0,5,8),true,(93487/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 2,[366, 47, 10, 347, 317],⟨areaIndex (0,2,9),true,(24909/250000)⟩⟩, .regular ⟨.polynomial 39,[321, 30, 362, 45, 9],⟨areaIndex (0,2,3),false,(786997/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[12, 333, 363, 35, 30],⟨areaIndex (0,2,7),true,(110169/1000000)⟩⟩, .regular ⟨.polynomial 4,[3, 50, 350, 11, 320],⟨areaIndex (2,5,9),true,(26327/250000)⟩⟩,
   .regular ⟨.polynomial 40,[48, 0, 340, 12, 33],⟨areaIndex (2,4,9),true,(61239/500000)⟩⟩, .regular ⟨.polynomial 41,[15, 329, 47, 338, 23],⟨areaIndex (0,4,8),true,(18499/125000)⟩⟩,
   .regular ⟨.polynomial 50,[0, 1, 15, 339, 326],⟨areaIndex (4,8,9),true,(47677/500000)⟩⟩, .regular ⟨.polynomial 42,[15, 335, 2, 10, 319],⟨areaIndex (2,3,4),true,(64491/500000)⟩⟩,
   .regular ⟨.polynomial 43,[16, 332, 341, 28, 26],⟨areaIndex (4,5,8),true,(154003/1000000)⟩⟩, .regular ⟨.polynomial 11,[15, 340, 339, 370, 367, 17, 38],⟨areaIndex (0,4,7),true,(189557/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 36, 338, 7, 15, 43, 328],⟨areaIndex (2,3,7),true,(96193/500000)⟩⟩, .regular ⟨.polynomial 14,[44, 338, 335, 348, 344, 50, 324],⟨areaIndex (2,7,8),true,(27579/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(27579/200000)⟩, ⟨areaIndex (2,3,7),true,(96193/500000)⟩, ⟨areaIndex (0,4,7),true,(189557/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(154003/1000000)⟩, ⟨areaIndex (2,3,4),true,(64491/500000)⟩, ⟨areaIndex (4,8,9),true,(47677/500000)⟩,
   ⟨areaIndex (0,4,8),true,(18499/125000)⟩, ⟨areaIndex (2,4,9),true,(61239/500000)⟩, ⟨areaIndex (2,5,9),true,(26327/250000)⟩,
   ⟨areaIndex (0,2,7),true,(110169/1000000)⟩, ⟨areaIndex (0,2,3),false,(786997/1000000)⟩, ⟨areaIndex (0,2,9),true,(24909/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 15,[20, 370, 368, 1, 373, 342, 332],⟨areaIndex (3,5,7),true,(631/5000)⟩⟩, .regular ⟨.polynomial 16,[369, 34, 15, 342, 22, 340, 325],⟨areaIndex (0,3,8),true,(102211/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[342, 2, 9, 340, 350, 338, 41],⟨areaIndex (7,8,9),true,(2973/25000)⟩⟩, .regular ⟨.polynomial 52,[335, 9, 348],⟨areaIndex (0,2,8),false,(159947/250000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 28, 4],⟨areaIndex (0,2,8),true,(89097/250000)⟩⟩, .regular ⟨.polynomial 54,[29, 367, 2],⟨areaIndex (0,8,9),true,(80061/250000)⟩⟩,
   .regular ⟨.polynomial 25,[351, 6, 342],⟨areaIndex (2,4,7),true,(64779/200000)⟩⟩, .regular ⟨.polynomial 26,[350, 7, 44],⟨areaIndex (2,5,8),true,(354877/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[349, 347, 11],⟨areaIndex (3,4,5),true,(340003/1000000)⟩⟩, .support 55 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [28, 44] ⟨areaIndex (0,1,9),true,(128897/1000000)⟩,
   .regular ⟨.polynomial 29,[1],⟨areaIndex (2,3,5),false,(659997/1000000)⟩⟩, .regular ⟨.polynomial 30,[15],⟨areaIndex (2,4,5),false,(435509/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(435509/500000)⟩, ⟨areaIndex (2,3,5),false,(659997/1000000)⟩, ⟨areaIndex (0,1,9),true,(128897/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(340003/1000000)⟩, ⟨areaIndex (2,5,8),true,(354877/1000000)⟩, ⟨areaIndex (2,4,7),true,(64779/200000)⟩,
   ⟨areaIndex (0,8,9),true,(80061/250000)⟩, ⟨areaIndex (0,2,8),true,(89097/250000)⟩, ⟨areaIndex (0,2,8),false,(159947/250000)⟩,
   ⟨areaIndex (7,8,9),true,(2973/25000)⟩, ⟨areaIndex (0,3,8),true,(102211/1000000)⟩, ⟨areaIndex (3,5,7),true,(631/5000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 30,[32],⟨areaIndex (2,3,4),false,(34521/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[347, 368, 15, 38, 24, 372, 20],⟨areaIndex (2,7,9),true,(98439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[24, 15, 384, 23, 37, 6, 353],⟨areaIndex (5,7,8),true,(24813/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[347, 8, 17, 24, 32, 363, 355],⟨areaIndex (3,7,9),true,(12567/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[348, 361, 22, 11, 27, 346],⟨areaIndex (0,8,9),false,(19453/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[349, 362, 23, 12, 390, 5],⟨areaIndex (2,5,8),false,(311439/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[350, 363, 24, 13, 35, 366, 358],⟨areaIndex (3,8,9),true,(124031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[15, 19, 43, 28, 387, 39, 22],⟨areaIndex (4,5,7),true,(26289/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[350, 25, 14, 26, 398, 36, 379],⟨areaIndex (1,2,8),true,(99591/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[10, 20, 364, 22, 25, 9],⟨areaIndex (2,4,7),false,(563559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[11, 21, 365, 23, 9, 347],⟨areaIndex (3,4,7),false,(442871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[11, 3, 366, 16, 355, 391],⟨areaIndex (0,4,7),false,(42463/100000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(42463/100000)⟩, ⟨areaIndex (3,4,7),false,(442871/1000000)⟩, ⟨areaIndex (2,4,7),false,(563559/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(99591/500000)⟩, ⟨areaIndex (4,5,7),true,(26289/125000)⟩, ⟨areaIndex (3,8,9),true,(124031/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(311439/500000)⟩, ⟨areaIndex (0,8,9),false,(19453/31250)⟩, ⟨areaIndex (3,7,9),true,(12567/62500)⟩,
   ⟨areaIndex (5,7,8),true,(24813/200000)⟩, ⟨areaIndex (2,7,9),true,(98439/1000000)⟩, ⟨areaIndex (2,3,4),false,(34521/125000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[2, 360, 24, 369, 46, 26],⟨areaIndex (0,4,8),true,(29629/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[3, 361, 25, 370, 45, 5],⟨areaIndex (4,5,8),true,(77077/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 11, 26, 369, 404, 402, 45],⟨areaIndex (0,1,7),true,(128323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[352, 1, 366, 368, 397, 29, 393],⟨areaIndex (0,7,8),true,(867/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[5, 364, 366, 369, 41, 396, 394],⟨areaIndex (0,5,8),true,(93523/1000000)⟩⟩, .regular ⟨.polynomial 31,[1, 365],⟨areaIndex (0,2,4),true,(28329/40000)⟩⟩,
   .regular ⟨.polynomial 32,[2, 366],⟨areaIndex (0,4,9),true,(28329/40000)⟩⟩, .regular ⟨.polynomial 33,[367, 16],⟨areaIndex (2,4,5),true,(144783/200000)⟩⟩,
   .regular ⟨.polynomial 47,[5, 4, 383],⟨areaIndex (0,1,8),true,(164849/500000)⟩⟩, .regular ⟨.polynomial 34,[31, 8, 374],⟨areaIndex (0,3,4),true,(85839/250000)⟩⟩,
   .regular ⟨.polynomial 35,[404, 396, 18],⟨areaIndex (0,3,9),true,(6048/15625)⟩⟩, .regular ⟨.polynomial 36,[14, 389, 380],⟨areaIndex (1,2,4),true,(192591/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(192591/500000)⟩, ⟨areaIndex (0,3,9),true,(6048/15625)⟩, ⟨areaIndex (0,3,4),true,(85839/250000)⟩,
   ⟨areaIndex (0,1,8),true,(164849/500000)⟩, ⟨areaIndex (2,4,5),true,(144783/200000)⟩, ⟨areaIndex (0,4,9),true,(28329/40000)⟩,
   ⟨areaIndex (0,2,4),true,(28329/40000)⟩, ⟨areaIndex (0,5,8),true,(93523/1000000)⟩, ⟨areaIndex (0,7,8),true,(867/8000)⟩,
   ⟨areaIndex (0,1,7),true,(128323/1000000)⟩, ⟨areaIndex (4,5,8),true,(77077/500000)⟩, ⟨areaIndex (0,4,8),true,(29629/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 0,[377, 375, 10],⟨areaIndex (3,4,5),true,(170077/500000)⟩⟩, .regular ⟨.polynomial 49,[413, 6, 27, 405, 371],⟨areaIndex (0,5,9),true,(96299/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[4, 404, 408, 406, 14],⟨areaIndex (0,3,5),true,(5973/62500)⟩⟩, .regular ⟨.polynomial 1,[417, 7, 412, 3, 371],⟨areaIndex (1,2,5),true,(117107/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[418, 47, 10, 399, 369],⟨areaIndex (0,2,9),true,(99673/1000000)⟩⟩, .regular ⟨.polynomial 39,[373, 30, 414, 45, 9],⟨areaIndex (0,2,3),false,(393221/500000)⟩⟩,
   .regular ⟨.polynomial 3,[12, 385, 415, 35, 30],⟨areaIndex (0,2,7),true,(110201/1000000)⟩⟩, .regular ⟨.polynomial 4,[3, 50, 402, 11, 372],⟨areaIndex (2,5,9),true,(21073/200000)⟩⟩,
   .regular ⟨.polynomial 40,[48, 0, 392, 12, 33],⟨areaIndex (2,4,9),true,(122597/1000000)⟩⟩, .regular ⟨.polynomial 41,[15, 381, 47, 390, 23],⟨areaIndex (0,4,8),true,(74077/500000)⟩⟩,
   .regular ⟨.polynomial 50,[0, 1, 15, 391, 378],⟨areaIndex (4,8,9),true,(95401/1000000)⟩⟩, .regular ⟨.polynomial 42,[15, 387, 2, 10, 371],⟨areaIndex (2,3,4),true,(25813/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(25813/200000)⟩, ⟨areaIndex (4,8,9),true,(95401/1000000)⟩, ⟨areaIndex (0,4,8),true,(74077/500000)⟩,
   ⟨areaIndex (2,4,9),true,(122597/1000000)⟩, ⟨areaIndex (2,5,9),true,(21073/200000)⟩, ⟨areaIndex (0,2,7),true,(110201/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(393221/500000)⟩, ⟨areaIndex (0,2,9),true,(99673/1000000)⟩, ⟨areaIndex (1,2,5),true,(117107/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(5973/62500)⟩, ⟨areaIndex (0,5,9),true,(96299/1000000)⟩, ⟨areaIndex (3,4,5),true,(170077/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 43,[16, 384, 393, 28, 26],⟨areaIndex (4,5,8),true,(19271/125000)⟩⟩, .regular ⟨.polynomial 11,[15, 392, 391, 422, 419, 17, 38],⟨areaIndex (0,4,7),true,(94851/500000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 36, 390, 7, 15, 43, 380],⟨areaIndex (2,3,7),true,(48129/250000)⟩⟩, .regular ⟨.polynomial 14,[44, 390, 387, 400, 396, 50, 376],⟨areaIndex (2,7,8),true,(34477/250000)⟩⟩,
   .regular ⟨.polynomial 15,[20, 422, 420, 1, 425, 394, 384],⟨areaIndex (3,5,7),true,(126223/1000000)⟩⟩, .regular ⟨.polynomial 16,[421, 34, 15, 394, 22, 392, 377],⟨areaIndex (0,3,8),true,(25557/250000)⟩⟩,
   .regular ⟨.polynomial 51,[394, 2, 9, 392, 402, 390, 41],⟨areaIndex (7,8,9),true,(119043/1000000)⟩⟩, .regular ⟨.polynomial 52,[387, 9, 400],⟨areaIndex (0,2,8),false,(319813/500000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 28, 4],⟨areaIndex (0,2,8),true,(89121/250000)⟩⟩, .regular ⟨.polynomial 54,[29, 419, 2],⟨areaIndex (0,8,9),true,(160209/500000)⟩⟩,
   .regular ⟨.polynomial 25,[403, 6, 394],⟨areaIndex (2,4,7),true,(80977/250000)⟩⟩, .regular ⟨.polynomial 26,[402, 7, 44],⟨areaIndex (2,5,8),true,(354973/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(354973/1000000)⟩, ⟨areaIndex (2,4,7),true,(80977/250000)⟩, ⟨areaIndex (0,8,9),true,(160209/500000)⟩,
   ⟨areaIndex (0,2,8),true,(89121/250000)⟩, ⟨areaIndex (0,2,8),false,(319813/500000)⟩, ⟨areaIndex (7,8,9),true,(119043/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(25557/250000)⟩, ⟨areaIndex (3,5,7),true,(126223/1000000)⟩, ⟨areaIndex (2,7,8),true,(34477/250000)⟩,
   ⟨areaIndex (2,3,7),true,(48129/250000)⟩, ⟨areaIndex (0,4,7),true,(94851/500000)⟩, ⟨areaIndex (4,5,8),true,(19271/125000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 27,[401, 399, 11],⟨areaIndex (3,4,5),true,(42521/125000)⟩⟩, .support 55 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [28, 44] ⟨areaIndex (0,1,9),true,(32269/250000)⟩,
   .regular ⟨.polynomial 29,[1],⟨areaIndex (2,3,5),false,(82479/125000)⟩⟩, .regular ⟨.polynomial 30,[15],⟨areaIndex (2,4,5),false,(174187/200000)⟩⟩,
   .regular ⟨.polynomial 30,[32],⟨areaIndex (2,3,4),false,(55217/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[399, 420, 15, 38, 24, 424, 20],⟨areaIndex (2,7,9),true,(19693/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[24, 15, 436, 23, 37, 6, 405],⟨areaIndex (5,7,8),true,(124107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[399, 8, 17, 24, 32, 415, 407],⟨areaIndex (3,7,9),true,(40229/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[400, 413, 22, 11, 33, 416, 408],⟨areaIndex (3,8,9),true,(2481/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[13, 17, 41, 26, 437, 37, 20],⟨areaIndex (4,5,7),true,(210437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[400, 23, 12, 24, 448, 34, 429],⟨areaIndex (1,2,8),true,(24923/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[8, 18, 414, 20, 23, 7],⟨areaIndex (2,4,7),false,(70423/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(70423/125000)⟩, ⟨areaIndex (1,2,8),true,(24923/125000)⟩, ⟨areaIndex (4,5,7),true,(210437/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(2481/20000)⟩, ⟨areaIndex (3,7,9),true,(40229/200000)⟩, ⟨areaIndex (5,7,8),true,(124107/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(19693/200000)⟩, ⟨areaIndex (2,3,4),false,(55217/200000)⟩, ⟨areaIndex (2,4,5),false,(174187/200000)⟩,
   ⟨areaIndex (2,3,5),false,(82479/125000)⟩, ⟨areaIndex (0,1,9),true,(32269/250000)⟩, ⟨areaIndex (3,4,5),true,(42521/125000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[9, 19, 415, 21, 7, 397],⟨areaIndex (3,4,7),false,(442809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[1, 409, 21, 418, 43, 23],⟨areaIndex (0,4,8),true,(2316/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[2, 410, 22, 419, 42, 4],⟨areaIndex (4,5,8),true,(154237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[400, 0, 414, 416, 445, 25, 441],⟨areaIndex (0,7,8),true,(54199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 412, 414, 417, 37, 444, 442],⟨areaIndex (0,5,8),true,(93539/1000000)⟩⟩, .regular ⟨.polynomial 31,[1, 413],⟨areaIndex (0,2,4),true,(88531/125000)⟩⟩,
   .regular ⟨.polynomial 32,[2, 414],⟨areaIndex (0,4,9),true,(88531/125000)⟩⟩, .regular ⟨.polynomial 33,[415, 12],⟨areaIndex (2,4,5),true,(723957/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[26, 6, 421],⟨areaIndex (0,3,4),true,(85863/250000)⟩⟩, .regular ⟨.polynomial 35,[451, 443, 13],⟨areaIndex (0,3,9),true,(77429/200000)⟩⟩,
   .regular ⟨.polynomial 36,[11, 436, 427],⟨areaIndex (1,2,4),true,(48173/125000)⟩⟩, .regular ⟨.polynomial 0,[424, 422, 8],⟨areaIndex (3,4,5),true,(340237/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(340237/1000000)⟩, ⟨areaIndex (1,2,4),true,(48173/125000)⟩, ⟨areaIndex (0,3,9),true,(77429/200000)⟩,
   ⟨areaIndex (0,3,4),true,(85863/250000)⟩, ⟨areaIndex (2,4,5),true,(723957/1000000)⟩, ⟨areaIndex (0,4,9),true,(88531/125000)⟩,
   ⟨areaIndex (0,2,4),true,(88531/125000)⟩, ⟨areaIndex (0,5,8),true,(93539/1000000)⟩, ⟨areaIndex (0,7,8),true,(54199/500000)⟩,
   ⟨areaIndex (4,5,8),true,(154237/1000000)⟩, ⟨areaIndex (0,4,8),true,(2316/15625)⟩, ⟨areaIndex (3,4,7),false,(442809/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 49,[460, 5, 22, 452, 418],⟨areaIndex (0,5,9),true,(48161/500000)⟩⟩, .regular ⟨.polynomial 1,[463, 5, 458, 2, 417],⟨areaIndex (1,2,5),true,(117133/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[418, 23, 459, 38, 6],⟨areaIndex (0,2,3),false,(157237/200000)⟩⟩, .regular ⟨.polynomial 3,[9, 430, 460, 28, 23],⟨areaIndex (0,2,7),true,(22043/200000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 43, 447, 8, 417],⟨areaIndex (2,5,9),true,(6587/62500)⟩⟩, .regular ⟨.polynomial 40,[41, 0, 437, 9, 26],⟨areaIndex (2,4,9),true,(122653/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 426, 40, 435, 18],⟨areaIndex (0,4,8),true,(37057/250000)⟩⟩, .regular ⟨.polynomial 50,[0, 1, 12, 436, 423],⟨areaIndex (4,8,9),true,(1491/15625)⟩⟩,
   .regular ⟨.polynomial 42,[12, 432, 2, 8, 416],⟨areaIndex (2,3,4),true,(8069/62500)⟩⟩, .regular ⟨.polynomial 43,[13, 429, 438, 23, 21],⟨areaIndex (4,5,8),true,(38561/250000)⟩⟩,
   .regular ⟨.polynomial 11,[13, 437, 436, 467, 464, 14, 31],⟨areaIndex (0,4,7),true,(189769/1000000)⟩⟩, .regular ⟨.polynomial 44,[14, 29, 435, 7, 13, 36, 425],⟨areaIndex (2,3,7),true,(192571/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(192571/1000000)⟩, ⟨areaIndex (0,4,7),true,(189769/1000000)⟩, ⟨areaIndex (4,5,8),true,(38561/250000)⟩,
   ⟨areaIndex (2,3,4),true,(8069/62500)⟩, ⟨areaIndex (4,8,9),true,(1491/15625)⟩, ⟨areaIndex (0,4,8),true,(37057/250000)⟩,
   ⟨areaIndex (2,4,9),true,(122653/1000000)⟩, ⟨areaIndex (2,5,9),true,(6587/62500)⟩, ⟨areaIndex (0,2,7),true,(22043/200000)⟩,
   ⟨areaIndex (0,2,3),false,(157237/200000)⟩, ⟨areaIndex (1,2,5),true,(117133/1000000)⟩, ⟨areaIndex (0,5,9),true,(48161/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 14,[37, 435, 432, 445, 441, 43, 421],⟨areaIndex (2,7,8),true,(68957/500000)⟩⟩, .regular ⟨.polynomial 15,[17, 467, 465, 1, 470, 439, 429],⟨areaIndex (3,5,7),true,(126233/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[466, 29, 13, 439, 19, 437, 422],⟨areaIndex (0,3,8),true,(20447/200000)⟩⟩, .regular ⟨.polynomial 51,[439, 2, 9, 437, 447, 435, 34],⟨areaIndex (7,8,9),true,(1191/10000)⟩⟩,
   .regular ⟨.polynomial 52,[432, 9, 445],⟨areaIndex (0,2,8),false,(9993/15625)⟩⟩, .regular ⟨.polynomial 54,[25, 463, 1],⟨areaIndex (0,8,9),true,(160249/500000)⟩⟩,
   .regular ⟨.polynomial 25,[447, 5, 438],⟨areaIndex (2,4,7),true,(161957/500000)⟩⟩, .regular ⟨.polynomial 26,[446, 6, 36],⟨areaIndex (2,5,8),true,(355021/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[445, 443, 10],⟨areaIndex (3,4,5),true,(85061/250000)⟩⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (2,3,5),false,(164939/250000)⟩⟩,
   .regular ⟨.polynomial 30,[13],⟨areaIndex (2,4,5),false,(54431/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[20, 11, 477, 19, 30, 3, 446],⟨areaIndex (5,7,8),true,(124127/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(124127/1000000)⟩, ⟨areaIndex (2,4,5),false,(54431/62500)⟩, ⟨areaIndex (2,3,5),false,(164939/250000)⟩,
   ⟨areaIndex (3,4,5),true,(85061/250000)⟩, ⟨areaIndex (2,5,8),true,(355021/1000000)⟩, ⟨areaIndex (2,4,7),true,(161957/500000)⟩,
   ⟨areaIndex (0,8,9),true,(160249/500000)⟩, ⟨areaIndex (0,2,8),false,(9993/15625)⟩, ⟨areaIndex (7,8,9),true,(1191/10000)⟩,
   ⟨areaIndex (0,3,8),true,(20447/200000)⟩, ⟨areaIndex (3,5,7),true,(126233/1000000)⟩, ⟨areaIndex (2,7,8),true,(68957/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[7, 11, 32, 20, 476, 28, 14],⟨areaIndex (4,5,7),true,(42099/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[439, 17, 7, 18, 487, 26, 468],⟨areaIndex (1,2,8),true,(49871/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[4, 12, 453, 14, 17, 3],⟨areaIndex (2,4,7),false,(70413/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[0, 447, 14, 456, 33, 16],⟨areaIndex (0,4,8),true,(7413/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[1, 448, 15, 457, 32, 3],⟨areaIndex (4,5,8),true,(6171/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[438, 0, 452, 454, 483, 18, 479],⟨areaIndex (0,7,8),true,(108409/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 450],⟨areaIndex (0,4,9),true,(708259/1000000)⟩⟩, .regular ⟨.polynomial 33,[451, 7],⟨areaIndex (2,4,5),true,(723977/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 4, 457],⟨areaIndex (0,3,4),true,(68699/200000)⟩⟩, .regular ⟨.polynomial 36,[7, 471, 462],⟨areaIndex (1,2,4),true,(96371/250000)⟩⟩,
   .regular ⟨.polynomial 43,[2, 454, 463, 9, 7],⟨areaIndex (4,5,8),true,(77139/500000)⟩⟩, .regular ⟨.polynomial 11,[2, 462, 461, 492, 489, 3, 13],⟨areaIndex (0,4,7),true,(949/5000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(949/5000)⟩, ⟨areaIndex (4,5,8),true,(77139/500000)⟩, ⟨areaIndex (1,2,4),true,(96371/250000)⟩,
   ⟨areaIndex (0,3,4),true,(68699/200000)⟩, ⟨areaIndex (2,4,5),true,(723977/1000000)⟩, ⟨areaIndex (0,4,9),true,(708259/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(108409/1000000)⟩, ⟨areaIndex (4,5,8),true,(6171/40000)⟩, ⟨areaIndex (0,4,8),true,(7413/50000)⟩,
   ⟨areaIndex (2,4,7),false,(70413/125000)⟩, ⟨areaIndex (1,2,8),true,(49871/250000)⟩, ⟨areaIndex (4,5,7),true,(42099/200000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 14,[17, 459, 456, 469, 465, 22, 445],⟨areaIndex (2,7,8),true,(137917/1000000)⟩⟩, .regular ⟨.polynomial 25,[466, 0, 457],⟨areaIndex (2,4,7),true,(323917/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[463, 461, 3],⟨areaIndex (3,4,5),true,(170139/500000)⟩⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (2,3,5),false,(329861/500000)⟩⟩,
   .regular ⟨.polynomial 30,[8],⟨areaIndex (2,3,4),false,(276023/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(276023/1000000)⟩, ⟨areaIndex (2,3,5),false,(329861/500000)⟩, ⟨areaIndex (3,4,5),true,(170139/500000)⟩,
   ⟨areaIndex (2,4,7),true,(323917/1000000)⟩, ⟨areaIndex (2,7,8),true,(137917/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(949/5000)⟩,
   ⟨areaIndex (0,4,9),true,(708259/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(96371/250000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),false,(276023/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(329861/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(323917/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(170139/500000)⟩]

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
  have hsub : exported.all (state37.contains) = true := by decide +kernel
  intro e he
  exact hb38 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpppmmpmStage1
