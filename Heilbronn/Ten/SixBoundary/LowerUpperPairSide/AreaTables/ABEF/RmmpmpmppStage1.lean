module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmmpmpmpp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmmpmpmppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((431261/1000000),(168467/200000)), ((163519/1000000),(589857/1000000)), ((93/250),(880359/1000000)), ((266369/500000),(907/1000)), ((70913/200000),(414901/500000)), ((294463/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((216183/1000000),(124887/200000)), ((16217/125000),(538273/1000000)), ((474627/1000000),(907/1000)), ((262553/1000000),(807987/1000000)), ((44869/62500),(1)), ((16217/125000),(157/250))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) true, Bracket.fact (1,5,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (4,7,9) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,8) true,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(425292334109/500000000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(128762709/200000000)⟩,
   ⟨areaIndex (1,3,5),false,(984792733/1000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(858555737623/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(179852682947/200000000000)⟩, ⟨areaIndex (0,1,4),false,(31678842863/40000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(70913/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(10400585367/100000000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(14292555571/40000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (425292334109/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (128762709/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (984792733/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (858555737623/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179852682947/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (31678842863/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (176095620581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (70913/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (10400585367/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (14292555571/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,3,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,3,4,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 1 2 3 5 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 2 1 3 4 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 3 1 2 4 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 3 0 5 7 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 7 0 2 4 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 4 0 3 7 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 4 3 5 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 5 0 1 3 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 5 0 3 4 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 5 1 3 4 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 4 7 0 1 2 3

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 8 0 1 2 3

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,2,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,3,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (2,3,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,5,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def terms24 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (1,3,4) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,4,9) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (2,3,4) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,4,5) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,4,9) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (2,5,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨3,0,1,7,8⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 0 7 2 3 4 5

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 2 3 0 5 7 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 2 5 1 4 7 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 2 7 0 1 3 5

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 4 8 1 2 3 5

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,1,3,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,1,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (0,1,7,9)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (0,2,7,9)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (2,4,5,7)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (0,2,4) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 7 9 0 2 3 5

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,2,4,7)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (1,4,8,9)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (3,5,7) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 0 3 1 2 5 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 2 4 3 7 8 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (0,1,3,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,4,5,7)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (4,7,8,9)

def clause60 : Clause := [(relation60.index facts false).getD []]

def terms61 : SignedPoly := [((-1),[(3,4,7),(0,3,7)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(0,3,4)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 0) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation62 : Relation := .plucker ⟨1,2,3,4,7⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 0 3 1 2 4 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   clause61_holds S hs,
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 51, 29],⟨areaIndex (0,3,7),false,(694479/1000000)⟩⟩, .regular ⟨.polynomial 1,[55, 45, 54, 48, 7],⟨areaIndex (0,1,7),true,(161/1600)⟩⟩,
   .regular ⟨.polynomial 2,[55, 43, 54, 47, 9],⟨areaIndex (0,3,5),true,(23427/250000)⟩⟩, .regular ⟨.polynomial 3,[56, 31, 1, 34, 10],⟨areaIndex (1,3,7),true,(7309/62500)⟩⟩,
   .regular ⟨.polynomial 4,[58, 27, 54, 36, 8],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 5,[55, 1, 49, 0, 13],⟨areaIndex (2,3,7),true,(62797/500000)⟩⟩,
   .regular ⟨.polynomial 6,[59, 29, 48, 1, 12],⟨areaIndex (1,3,9),true,(26123/250000)⟩⟩, .regular ⟨.polynomial 7,[57, 20, 50, 1, 6],⟨areaIndex (2,3,8),true,(54877/500000)⟩⟩,
   .regular ⟨.polynomial 8,[23, 62, 27, 61, 2, 60, 9],⟨areaIndex (0,1,7),true,(10583/100000)⟩⟩, .regular ⟨.polynomial 9,[40, 56, 26, 63, 37, 59, 14],⟨areaIndex (1,3,7),true,(67809/500000)⟩⟩,
   .regular ⟨.polynomial 10,[46, 54, 38, 60, 44, 55, 18],⟨areaIndex (2,4,7),true,(56879/500000)⟩⟩, .regular ⟨.polynomial 11,[50, 4, 48, 41, 49, 1, 19],⟨areaIndex (5,7,9),true,(12333/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(12333/125000)⟩, ⟨areaIndex (2,4,7),true,(56879/500000)⟩, ⟨areaIndex (1,3,7),true,(67809/500000)⟩,
   ⟨areaIndex (0,1,7),true,(10583/100000)⟩, ⟨areaIndex (2,3,8),true,(54877/500000)⟩, ⟨areaIndex (1,3,9),true,(26123/250000)⟩,
   ⟨areaIndex (2,3,7),true,(62797/500000)⟩, ⟨areaIndex (1,2,3),true,(52731/500000)⟩, ⟨areaIndex (1,3,7),true,(7309/62500)⟩,
   ⟨areaIndex (0,3,5),true,(23427/250000)⟩, ⟨areaIndex (0,1,7),true,(161/1600)⟩, ⟨areaIndex (0,3,7),false,(694479/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[32, 3, 52, 46, 58, 40, 17],⟨areaIndex (1,7,9),true,(47417/500000)⟩⟩, .regular ⟨.polynomial 13,[57, 34, 26, 62, 56, 2, 15],⟨areaIndex (0,7,8),true,(108349/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[29, 35, 27, 36, 28, 3, 16],⟨areaIndex (5,7,8),true,(6747/62500)⟩⟩, .regular ⟨.polynomial 15,[68, 34, 5, 63, 59, 50, 16],⟨areaIndex (0,1,7),true,(26699/250000)⟩⟩,
   .regular ⟨.polynomial 16,[61, 35, 33, 64, 60, 38, 17],⟨areaIndex (0,4,7),true,(34841/250000)⟩⟩, .regular ⟨.polynomial 17,[48, 36, 34, 52, 45, 41, 17],⟨areaIndex (1,3,7),true,(136889/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[72, 35, 13, 1, 68, 46, 26],⟨areaIndex (2,4,7),true,(23893/200000)⟩⟩, .regular ⟨.polynomial 19,[73, 32, 14, 5, 69, 44, 27],⟨areaIndex (2,7,8),true,(12013/125000)⟩⟩,
   .regular ⟨.polynomial 20,[67, 6, 0],⟨areaIndex (0,2,8),true,(297453/1000000)⟩⟩, .regular ⟨.polynomial 21,[64, 7, 34],⟨areaIndex (0,3,7),true,(294349/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 43, 38],⟨areaIndex (2,3,4),true,(147877/500000)⟩⟩, .regular ⟨.polynomial 23,[37, 36, 8],⟨areaIndex (3,5,7),true,(4593/15625)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(4593/15625)⟩, ⟨areaIndex (2,3,4),true,(147877/500000)⟩, ⟨areaIndex (0,3,7),true,(294349/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(297453/1000000)⟩, ⟨areaIndex (2,7,8),true,(12013/125000)⟩, ⟨areaIndex (2,4,7),true,(23893/200000)⟩,
   ⟨areaIndex (1,3,7),true,(136889/1000000)⟩, ⟨areaIndex (0,4,7),true,(34841/250000)⟩, ⟨areaIndex (0,1,7),true,(26699/250000)⟩,
   ⟨areaIndex (5,7,8),true,(6747/62500)⟩, ⟨areaIndex (0,7,8),true,(108349/1000000)⟩, ⟨areaIndex (1,7,9),true,(47417/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[19],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 25,[43],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 25,[50],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (2,4,5),false,(352123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[35, 56, 11, 12, 78, 23, 5],⟨areaIndex (2,3,7),true,(200233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[36, 57, 12, 13, 8, 62, 50],⟨areaIndex (2,7,8),true,(7313/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[37, 58, 13, 14, 76, 62, 50],⟨areaIndex (2,7,9),true,(139923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,3, false⟩,[37, 2, 9, 78, 37],⟨areaIndex (0,3,7),false,(606031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[38, 3, 10, 79, 73, 54, 50],⟨areaIndex (4,5,7),true,(22327/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[39, 25, 76, 12, 74, 55, 51],⟨areaIndex (4,5,8),true,(2401/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[2, 47, 20, 77, 87, 16],⟨areaIndex (1,3,8),true,(63753/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[3, 48, 21, 78, 85, 6],⟨areaIndex (2,3,8),true,(68613/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(68613/500000)⟩, ⟨areaIndex (1,3,8),true,(63753/500000)⟩, ⟨areaIndex (4,5,8),true,(2401/20000)⟩,
   ⟨areaIndex (4,5,7),true,(22327/125000)⟩, ⟨areaIndex (0,3,7),false,(606031/1000000)⟩, ⟨areaIndex (2,7,9),true,(139923/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(7313/62500)⟩, ⟨areaIndex (2,3,7),true,(200233/1000000)⟩, ⟨areaIndex (2,4,5),false,(352123/500000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(52731/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[38, 52, 57, 0, 70, 18, 64],⟨areaIndex (1,7,8),true,(99339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 13, 56, 8, 91, 90, 89],⟨areaIndex (0,1,7),true,(2416/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[12, 14, 57, 9, 44, 35],⟨areaIndex (0,3,7),false,(117569/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[13, 15, 58, 10, 13],⟨areaIndex (3,5,7),false,(613767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 7, 59, 21, 42, 13],⟨areaIndex (3,4,7),false,(501489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[0, 52, 54, 57, 34, 67, 28],⟨areaIndex (1,8,9),true,(65389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[1, 53, 55, 58, 65, 62, 11],⟨areaIndex (2,8,9),true,(27239/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[3, 28, 56, 57, 38, 18, 77],⟨areaIndex (1,2,8),true,(2427/25000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 57],⟨areaIndex (0,1,3),true,(699189/1000000)⟩⟩, .regular ⟨.polynomial 28,[15, 58],⟨areaIndex (0,2,3),true,(358429/500000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 59],⟨areaIndex (1,3,5),true,(699189/1000000)⟩⟩, .regular ⟨.polynomial 30,[17, 60],⟨areaIndex (2,3,5),true,(358429/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(358429/500000)⟩, ⟨areaIndex (1,3,5),true,(699189/1000000)⟩, ⟨areaIndex (0,2,3),true,(358429/500000)⟩,
   ⟨areaIndex (0,1,3),true,(699189/1000000)⟩, ⟨areaIndex (1,2,8),true,(2427/25000)⟩, ⟨areaIndex (2,8,9),true,(27239/200000)⟩,
   ⟨areaIndex (1,8,9),true,(65389/500000)⟩, ⟨areaIndex (3,4,7),false,(501489/1000000)⟩, ⟨areaIndex (3,5,7),false,(613767/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(117569/200000)⟩, ⟨areaIndex (0,1,7),true,(2416/15625)⟩, ⟨areaIndex (1,7,8),true,(99339/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[13, 75, 64],⟨areaIndex (1,3,4),true,(156753/500000)⟩⟩, .regular ⟨.polynomial 32,[76, 7, 58],⟨areaIndex (1,4,9),true,(158389/500000)⟩⟩,
   .regular ⟨.polynomial 33,[14, 71, 66],⟨areaIndex (2,3,4),true,(161613/500000)⟩⟩, .regular ⟨.polynomial 34,[32, 70, 18],⟨areaIndex (2,4,5),true,(391081/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[73, 9, 61],⟨areaIndex (2,4,9),true,(64439/200000)⟩⟩, .regular ⟨.polynomial 36,[72, 22, 41],⟨areaIndex (2,5,9),true,(331587/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[9, 82, 16, 5, 61],⟨areaIndex (1,3,7),true,(143313/1000000)⟩⟩, .regular ⟨.polynomial 4,[109, 78, 9, 87, 59],⟨areaIndex (1,2,3),true,(4341/40000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 75, 104, 27, 30],⟨areaIndex (0,2,7),true,(47017/500000)⟩⟩, .regular ⟨.polynomial 6,[12, 80, 99, 1, 63],⟨areaIndex (1,3,9),true,(105979/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 71, 101, 3, 19],⟨areaIndex (1,3,8),true,(16661/125000)⟩⟩, .regular ⟨.polynomial 7,[13, 72, 102, 30, 20],⟨areaIndex (2,3,8),true,(2267/15625)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(2267/15625)⟩, ⟨areaIndex (1,3,8),true,(16661/125000)⟩, ⟨areaIndex (1,3,9),true,(105979/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(47017/500000)⟩, ⟨areaIndex (1,2,3),true,(4341/40000)⟩, ⟨areaIndex (1,3,7),true,(143313/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(331587/1000000)⟩, ⟨areaIndex (2,4,9),true,(64439/200000)⟩, ⟨areaIndex (2,4,5),true,(391081/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(161613/500000)⟩, ⟨areaIndex (1,4,9),true,(158389/500000)⟩, ⟨areaIndex (1,3,4),true,(156753/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[108, 78, 101, 12, 32],⟨areaIndex (0,3,5),true,(53473/500000)⟩⟩, .regular ⟨.polynomial 40,[10, 100, 79, 4, 9, 39, 35],⟨areaIndex (0,4,7),true,(169701/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[101, 85, 99, 14, 100, 33, 68],⟨areaIndex (5,7,9),true,(104461/1000000)⟩⟩, .regular ⟨.polynomial 13,[41, 84, 76, 112, 106, 44, 65],⟨areaIndex (0,7,8),true,(11139/100000)⟩⟩,
   .regular ⟨.polynomial 14,[40, 85, 77, 12, 78, 45, 66],⟨areaIndex (5,7,8),true,(116211/1000000)⟩⟩, .regular ⟨.polynomial 17,[16, 84, 82, 40, 93, 17, 37],⟨areaIndex (1,3,7),true,(88923/500000)⟩⟩,
   .regular ⟨.polynomial 42,[94, 12, 76, 41, 16, 85, 38],⟨areaIndex (1,7,9),true,(127401/1000000)⟩⟩, .regular ⟨.polynomial 43,[22, 86, 6, 101, 119, 38, 70],⟨areaIndex (0,2,7),true,(95037/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[122, 85, 12, 6, 22, 96, 76],⟨areaIndex (2,4,7),true,(126103/1000000)⟩⟩, .regular ⟨.polynomial 44,[13, 35, 22, 90, 44, 85, 43],⟨areaIndex (1,4,8),true,(96869/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[78, 32, 4],⟨areaIndex (0,3,7),false,(548009/1000000)⟩⟩, .regular ⟨.polynomial 46,[33, 7, 34],⟨areaIndex (0,1,8),true,(365353/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(365353/1000000)⟩, ⟨areaIndex (0,3,7),false,(548009/1000000)⟩, ⟨areaIndex (1,4,8),true,(96869/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(126103/1000000)⟩, ⟨areaIndex (0,2,7),true,(95037/1000000)⟩, ⟨areaIndex (1,7,9),true,(127401/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(88923/500000)⟩, ⟨areaIndex (5,7,8),true,(116211/1000000)⟩, ⟨areaIndex (0,7,8),true,(11139/100000)⟩,
   ⟨areaIndex (5,7,9),true,(104461/1000000)⟩, ⟨areaIndex (0,4,7),true,(169701/1000000)⟩, ⟨areaIndex (0,3,5),true,(53473/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[34, 109, 5],⟨areaIndex (0,1,9),true,(15001/40000)⟩⟩, .regular ⟨.polynomial 20,[5, 9, 43],⟨areaIndex (0,2,8),true,(64687/200000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 111, 43],⟨areaIndex (0,2,9),true,(8199/25000)⟩⟩, .regular ⟨.polynomial 21,[118, 11, 88],⟨areaIndex (0,3,7),true,(29739/100000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 97, 92],⟨areaIndex (2,3,4),true,(20693/62500)⟩⟩, .regular ⟨.polynomial 49,[8, 96, 44],⟨areaIndex (2,4,5),true,(397719/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[92, 91, 13],⟨areaIndex (3,5,7),true,(302211/1000000)⟩⟩, .regular ⟨.polynomial 24,[23],⟨areaIndex (1,2,5),true,(4341/40000)⟩⟩,
   .regular ⟨.polynomial 25,[32],⟨areaIndex (3,4,5),false,(141571/500000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (2,4,5),false,(41807/62500)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (2,3,4),false,(602281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[91, 24, 126, 11, 137, 89],⟨areaIndex (0,2,8),false,(26333/40000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(26333/40000)⟩, ⟨areaIndex (2,3,4),false,(602281/1000000)⟩, ⟨areaIndex (2,4,5),false,(41807/62500)⟩,
   ⟨areaIndex (3,4,5),false,(141571/500000)⟩, ⟨areaIndex (1,2,5),true,(4341/40000)⟩, ⟨areaIndex (3,5,7),true,(302211/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(397719/1000000)⟩, ⟨areaIndex (2,3,4),true,(20693/62500)⟩, ⟨areaIndex (0,3,7),true,(29739/100000)⟩,
   ⟨areaIndex (0,2,9),true,(8199/25000)⟩, ⟨areaIndex (0,2,8),true,(64687/200000)⟩, ⟨areaIndex (0,1,9),true,(15001/40000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[91, 112, 22, 46, 38, 28, 7],⟨areaIndex (2,3,7),true,(223413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[92, 113, 23, 47, 11, 41, 106],⟨areaIndex (2,7,8),true,(120933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[93, 114, 24, 48, 11, 118, 33],⟨areaIndex (2,7,9),true,(82669/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[93, 2, 11, 19, 128, 9, 105],⟨areaIndex (4,5,7),true,(193771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[94, 28, 131, 14, 129, 10, 106],⟨areaIndex (4,5,8),true,(124513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[5, 3, 25, 21, 131, 112, 101],⟨areaIndex (3,7,9),true,(127167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[19, 103, 26, 133, 45, 24],⟨areaIndex (1,3,8),true,(148837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,9, false⟩,[20, 104, 27, 134, 18, 33, 24],⟨areaIndex (1,8,9),true,(19409/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[21, 105, 28, 135, 46, 7],⟨areaIndex (2,3,8),true,(9973/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[10, 109, 114, 0, 127, 27, 121],⟨areaIndex (1,7,8),true,(106101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[68, 15, 113, 9, 148, 49, 146],⟨areaIndex (0,1,7),true,(38789/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[69, 16, 114, 10, 49, 143],⟨areaIndex (0,2,7),true,(96411/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(96411/1000000)⟩, ⟨areaIndex (0,1,7),true,(38789/250000)⟩, ⟨areaIndex (1,7,8),true,(106101/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(9973/62500)⟩, ⟨areaIndex (1,8,9),true,(19409/125000)⟩, ⟨areaIndex (1,3,8),true,(148837/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(127167/1000000)⟩, ⟨areaIndex (4,5,8),true,(124513/1000000)⟩, ⟨areaIndex (4,5,7),true,(193771/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(82669/500000)⟩, ⟨areaIndex (2,7,8),true,(120933/1000000)⟩, ⟨areaIndex (2,3,7),true,(223413/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[70, 17, 115, 11, 70],⟨areaIndex (3,5,7),false,(590587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 9, 116, 28, 14, 16],⟨areaIndex (3,4,7),false,(458381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[0, 109, 111, 114, 121, 45, 11],⟨areaIndex (2,8,9),true,(154177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 34, 112, 113, 43, 19, 133],⟨areaIndex (1,2,8),true,(98499/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 113],⟨areaIndex (0,1,3),true,(705951/1000000)⟩⟩, .regular ⟨.polynomial 28,[15, 114],⟨areaIndex (0,2,3),true,(720783/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 115],⟨areaIndex (1,3,5),true,(705951/1000000)⟩⟩, .regular ⟨.polynomial 30,[17, 116],⟨areaIndex (2,3,5),true,(720783/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[112, 9, 38],⟨areaIndex (0,3,7),false,(547477/1000000)⟩⟩, .regular ⟨.polynomial 50,[9, 43, 36],⟨areaIndex (0,2,4),true,(78443/200000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 36, 122],⟨areaIndex (1,3,4),true,(169353/500000)⟩⟩, .regular ⟨.polynomial 32,[37, 15, 116],⟨areaIndex (1,4,9),true,(345141/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(345141/1000000)⟩, ⟨areaIndex (1,3,4),true,(169353/500000)⟩, ⟨areaIndex (0,2,4),true,(78443/200000)⟩,
   ⟨areaIndex (0,3,7),false,(547477/1000000)⟩, ⟨areaIndex (2,3,5),true,(720783/1000000)⟩, ⟨areaIndex (1,3,5),true,(705951/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(720783/1000000)⟩, ⟨areaIndex (0,1,3),true,(705951/1000000)⟩, ⟨areaIndex (1,2,8),true,(98499/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(154177/1000000)⟩, ⟨areaIndex (3,4,7),false,(458381/1000000)⟩, ⟨areaIndex (3,5,7),false,(590587/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 33,[15, 129, 124],⟨areaIndex (2,3,4),true,(10799/31250)⟩⟩, .regular ⟨.polynomial 34,[40, 128, 21],⟨areaIndex (2,4,5),true,(206437/500000)⟩⟩,
   .regular ⟨.polynomial 35,[131, 11, 119],⟨areaIndex (2,4,9),true,(340177/1000000)⟩⟩, .regular ⟨.polynomial 36,[130, 24, 48],⟨areaIndex (2,5,9),true,(362799/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[166, 135, 10, 144, 116],⟨areaIndex (1,2,3),true,(109051/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 132, 161, 28, 87],⟨areaIndex (0,2,7),true,(96813/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 137, 156, 1, 120],⟨areaIndex (1,3,9),true,(106841/1000000)⟩⟩, .regular ⟨.polynomial 38,[14, 128, 158, 49, 10],⟨areaIndex (1,3,8),true,(15013/100000)⟩⟩,
   .regular ⟨.polynomial 51,[55, 23, 159, 12, 122],⟨areaIndex (3,5,8),true,(46759/500000)⟩⟩, .regular ⟨.polynomial 7,[15, 130, 160, 32, 12],⟨areaIndex (2,3,8),true,(16039/100000)⟩⟩,
   .regular ⟨.polynomial 39,[166, 136, 159, 14, 36],⟨areaIndex (0,3,5),true,(113141/1000000)⟩⟩, .regular ⟨.polynomial 40,[10, 158, 137, 5, 9, 43, 93],⟨areaIndex (0,4,7),true,(90367/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(90367/500000)⟩, ⟨areaIndex (0,3,5),true,(113141/1000000)⟩, ⟨areaIndex (2,3,8),true,(16039/100000)⟩,
   ⟨areaIndex (3,5,8),true,(46759/500000)⟩, ⟨areaIndex (1,3,8),true,(15013/100000)⟩, ⟨areaIndex (1,3,9),true,(106841/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(96813/1000000)⟩, ⟨areaIndex (1,2,3),true,(109051/1000000)⟩, ⟨areaIndex (2,5,9),true,(362799/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(340177/1000000)⟩, ⟨areaIndex (2,4,5),true,(206437/500000)⟩, ⟨areaIndex (2,3,4),true,(10799/31250)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 13,[44, 141, 133, 14, 163, 51, 37],⟨areaIndex (0,7,8),true,(25191/200000)⟩⟩, .regular ⟨.polynomial 14,[42, 142, 134, 11, 4, 52, 38],⟨areaIndex (5,7,8),true,(64999/500000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 141, 139, 42, 150, 18, 40],⟨areaIndex (1,3,7),true,(192567/1000000)⟩⟩, .regular ⟨.polynomial 42,[151, 11, 133, 43, 15, 142, 41],⟨areaIndex (1,7,9),true,(143691/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[23, 143, 5, 158, 176, 39, 127],⟨areaIndex (0,2,7),true,(1969/20000)⟩⟩, .regular ⟨.polynomial 18,[179, 142, 12, 5, 23, 153, 133],⟨areaIndex (2,4,7),true,(63993/500000)⟩⟩,
   .regular ⟨.polynomial 44,[13, 37, 23, 147, 46, 142, 100],⟨areaIndex (1,4,8),true,(98483/1000000)⟩⟩, .regular ⟨.polynomial 52,[23, 164, 8, 40, 175, 37, 133],⟨areaIndex (5,7,9),true,(21699/200000)⟩⟩,
   .regular ⟨.polynomial 45,[136, 33, 5],⟨areaIndex (0,3,7),false,(133189/250000)⟩⟩, .regular ⟨.polynomial 46,[34, 8, 35],⟨areaIndex (0,1,8),true,(96803/250000)⟩⟩,
   .regular ⟨.polynomial 53,[5, 10, 4],⟨areaIndex (0,2,4),true,(40717/100000)⟩⟩, .regular ⟨.polynomial 20,[6, 10, 45],⟨areaIndex (0,2,8),true,(172669/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(172669/500000)⟩, ⟨areaIndex (0,2,4),true,(40717/100000)⟩, ⟨areaIndex (0,1,8),true,(96803/250000)⟩,
   ⟨areaIndex (0,3,7),false,(133189/250000)⟩, ⟨areaIndex (5,7,9),true,(21699/200000)⟩, ⟨areaIndex (1,4,8),true,(98483/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(63993/500000)⟩, ⟨areaIndex (0,2,7),true,(1969/20000)⟩, ⟨areaIndex (1,7,9),true,(143691/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(192567/1000000)⟩, ⟨areaIndex (5,7,8),true,(64999/500000)⟩, ⟨areaIndex (0,7,8),true,(25191/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 48,[7, 169, 45],⟨areaIndex (0,2,9),true,(89197/250000)⟩⟩, .regular ⟨.polynomial 21,[176, 12, 146],⟨areaIndex (0,3,7),true,(62391/200000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 42, 143],⟨areaIndex (1,4,9),true,(69351/200000)⟩⟩, .regular ⟨.polynomial 22,[17, 156, 151],⟨areaIndex (2,3,4),true,(34639/100000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 155, 48],⟨areaIndex (2,4,5),true,(414757/1000000)⟩⟩, .regular ⟨.polynomial 23,[20, 150, 15],⟨areaIndex (3,5,7),true,(79129/250000)⟩⟩,
   .regular ⟨.polynomial 24,[25],⟨areaIndex (1,2,5),true,(109051/1000000)⟩⟩, .regular ⟨.polynomial 25,[35],⟨areaIndex (3,4,5),false,(279217/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (2,4,5),false,(65361/100000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (2,3,4),false,(585243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[150, 26, 185, 12, 196, 148],⟨areaIndex (0,2,8),false,(160281/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[150, 171, 23, 48, 41, 30, 7],⟨areaIndex (2,3,7),true,(227383/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(227383/1000000)⟩, ⟨areaIndex (0,2,8),false,(160281/250000)⟩, ⟨areaIndex (2,3,4),false,(585243/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(65361/100000)⟩, ⟨areaIndex (3,4,5),false,(279217/1000000)⟩, ⟨areaIndex (1,2,5),true,(109051/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(79129/250000)⟩, ⟨areaIndex (2,4,5),true,(414757/1000000)⟩, ⟨areaIndex (2,3,4),true,(34639/100000)⟩,
   ⟨areaIndex (1,4,9),true,(69351/200000)⟩, ⟨areaIndex (0,3,7),true,(62391/200000)⟩, ⟨areaIndex (0,2,9),true,(89197/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[151, 172, 24, 49, 12, 44, 165],⟨areaIndex (2,7,8),true,(61943/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[152, 173, 25, 50, 12, 177, 34],⟨areaIndex (2,7,9),true,(431/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[152, 2, 12, 21, 187, 9, 164],⟨areaIndex (4,5,7),true,(204617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[153, 29, 190, 15, 28, 43],⟨areaIndex (3,5,8),true,(94721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[154, 30, 191, 16, 189, 11, 166],⟨areaIndex (4,5,8),true,(5051/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[6, 4, 28, 24, 191, 172, 161],⟨areaIndex (3,7,9),true,(128941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[21, 163, 29, 193, 49, 27],⟨areaIndex (1,3,8),true,(9803/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[22, 164, 30, 194, 49, 7],⟨areaIndex (2,3,8),true,(33103/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[10, 168, 173, 0, 186, 29, 180],⟨areaIndex (1,7,8),true,(54411/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[127, 15, 172, 9, 207, 52, 205],⟨areaIndex (0,1,7),true,(155849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[128, 16, 173, 10, 128],⟨areaIndex (3,5,7),false,(586617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 8, 174, 29, 13, 15],⟨areaIndex (3,4,7),false,(442047/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(442047/1000000)⟩, ⟨areaIndex (3,5,7),false,(586617/1000000)⟩, ⟨areaIndex (0,1,7),true,(155849/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(54411/500000)⟩, ⟨areaIndex (2,3,8),true,(33103/200000)⟩, ⟨areaIndex (1,3,8),true,(9803/62500)⟩,
   ⟨areaIndex (3,7,9),true,(128941/1000000)⟩, ⟨areaIndex (4,5,8),true,(5051/40000)⟩, ⟨areaIndex (3,5,8),true,(94721/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(204617/1000000)⟩, ⟨areaIndex (2,7,9),true,(431/2500)⟩, ⟨areaIndex (2,7,8),true,(61943/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[0, 167, 169, 172, 41, 21, 32],⟨areaIndex (1,8,9),true,(165067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[1, 168, 170, 173, 180, 46, 11],⟨areaIndex (2,8,9),true,(80853/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[3, 36, 171, 10, 45, 19, 192],⟨areaIndex (1,2,8),true,(99101/1000000)⟩⟩, .regular ⟨.polynomial 27,[6, 172],⟨areaIndex (0,1,3),true,(11073/15625)⟩⟩,
   .regular ⟨.polynomial 28,[15, 173],⟨areaIndex (0,2,3),true,(90467/125000)⟩⟩, .regular ⟨.polynomial 29,[8, 174],⟨areaIndex (1,3,5),true,(11073/15625)⟩⟩,
   .regular ⟨.polynomial 30,[17, 175],⟨areaIndex (2,3,5),true,(90467/125000)⟩⟩, .regular ⟨.polynomial 0,[171, 9, 40],⟨areaIndex (0,3,7),false,(532063/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 37, 180],⟨areaIndex (1,3,4),true,(348331/1000000)⟩⟩, .regular ⟨.polynomial 32,[38, 8, 174],⟨areaIndex (1,4,9),true,(7131/20000)⟩⟩,
   .regular ⟨.polynomial 33,[14, 187, 182],⟨areaIndex (2,3,4),true,(70303/200000)⟩⟩, .regular ⟨.polynomial 34,[41, 186, 20],⟨areaIndex (2,4,5),true,(425603/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(425603/1000000)⟩, ⟨areaIndex (2,3,4),true,(70303/200000)⟩, ⟨areaIndex (1,4,9),true,(7131/20000)⟩,
   ⟨areaIndex (1,3,4),true,(348331/1000000)⟩, ⟨areaIndex (0,3,7),false,(532063/1000000)⟩, ⟨areaIndex (2,3,5),true,(90467/125000)⟩,
   ⟨areaIndex (1,3,5),true,(11073/15625)⟩, ⟨areaIndex (0,2,3),true,(90467/125000)⟩, ⟨areaIndex (0,1,3),true,(11073/15625)⟩,
   ⟨areaIndex (1,2,8),true,(99101/1000000)⟩, ⟨areaIndex (2,8,9),true,(80853/500000)⟩, ⟨areaIndex (1,8,9),true,(165067/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 35,[189, 10, 177],⟨areaIndex (2,4,9),true,(173853/500000)⟩⟩, .regular ⟨.polynomial 36,[188, 23, 41],⟨areaIndex (2,5,9),true,(74779/200000)⟩⟩,
   .regular ⟨.polynomial 55,[22, 183, 48],⟨areaIndex (3,5,7),true,(317719/1000000)⟩⟩, .regular ⟨.polynomial 4,[225, 194, 10, 203, 175],⟨areaIndex (1,2,3),true,(109447/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 195, 214, 0, 178],⟨areaIndex (1,3,9),true,(21449/200000)⟩⟩, .regular ⟨.polynomial 38,[13, 186, 216, 50, 9],⟨areaIndex (1,3,8),true,(19691/125000)⟩⟩,
   .regular ⟨.polynomial 51,[55, 22, 217, 11, 180],⟨areaIndex (3,5,8),true,(95671/1000000)⟩⟩, .regular ⟨.polynomial 7,[14, 188, 218, 31, 11],⟨areaIndex (2,3,8),true,(166247/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[224, 194, 217, 13, 35],⟨areaIndex (0,3,5),true,(11621/100000)⟩⟩, .regular ⟨.polynomial 56,[38, 43, 196, 17, 211, 0, 183],⟨areaIndex (1,5,7),true,(123137/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 217, 196, 53, 10, 44, 152],⟨areaIndex (0,4,7),true,(4813/25000)⟩⟩, .regular ⟨.polynomial 13,[45, 200, 192, 48, 222, 53, 37],⟨areaIndex (0,7,8),true,(134613/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(134613/1000000)⟩, ⟨areaIndex (0,4,7),true,(4813/25000)⟩, ⟨areaIndex (1,5,7),true,(123137/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(11621/100000)⟩, ⟨areaIndex (2,3,8),true,(166247/1000000)⟩, ⟨areaIndex (3,5,8),true,(95671/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(19691/125000)⟩, ⟨areaIndex (1,3,9),true,(21449/200000)⟩, ⟨areaIndex (1,2,3),true,(109447/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(317719/1000000)⟩, ⟨areaIndex (2,5,9),true,(74779/200000)⟩, ⟨areaIndex (2,4,9),true,(173853/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 14,[9, 201, 193, 12, 5, 54, 38],⟨areaIndex (5,7,8),true,(69521/500000)⟩⟩, .regular ⟨.polynomial 57,[194, 12, 193, 55, 31, 202, 39],⟨areaIndex (7,8,9),true,(96081/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[17, 201, 199, 43, 210, 19, 41],⟨areaIndex (1,3,7),true,(19909/100000)⟩⟩, .regular ⟨.polynomial 42,[211, 13, 193, 44, 17, 202, 42],⟨areaIndex (1,7,9),true,(75241/500000)⟩⟩,
   .regular ⟨.polynomial 43,[24, 203, 7, 218, 236, 40, 187],⟨areaIndex (0,2,7),true,(99371/1000000)⟩⟩, .regular ⟨.polynomial 18,[239, 202, 13, 6, 24, 213, 193],⟨areaIndex (2,4,7),true,(32461/250000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 37, 24, 207, 47, 202, 160],⟨areaIndex (1,4,8),true,(99083/1000000)⟩⟩, .regular ⟨.polynomial 52,[24, 224, 10, 41, 235, 37, 193],⟨areaIndex (5,7,9),true,(110461/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[196, 34, 5],⟨areaIndex (0,3,7),false,(26277/50000)⟩⟩, .regular ⟨.polynomial 58,[197, 232, 15],⟨areaIndex (0,1,8),false,(629951/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[36, 10, 37],⟨areaIndex (0,1,8),true,(99821/250000)⟩⟩, .regular ⟨.polynomial 53,[6, 12, 5],⟨areaIndex (0,2,4),true,(84347/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(84347/200000)⟩, ⟨areaIndex (0,1,8),true,(99821/250000)⟩, ⟨areaIndex (0,1,8),false,(629951/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(26277/50000)⟩, ⟨areaIndex (5,7,9),true,(110461/1000000)⟩, ⟨areaIndex (1,4,8),true,(99083/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(32461/250000)⟩, ⟨areaIndex (0,2,7),true,(99371/1000000)⟩, ⟨areaIndex (1,7,9),true,(75241/500000)⟩,
   ⟨areaIndex (1,3,7),true,(19909/100000)⟩, ⟨areaIndex (7,8,9),true,(96081/1000000)⟩, ⟨areaIndex (5,7,8),true,(69521/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 20,[7, 12, 47],⟨areaIndex (0,2,8),true,(35787/100000)⟩⟩, .regular ⟨.polynomial 48,[8, 230, 47],⟨areaIndex (0,2,9),true,(364771/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[237, 14, 207],⟨areaIndex (0,3,7),true,(320613/1000000)⟩⟩, .regular ⟨.polynomial 59,[223, 17, 48],⟨areaIndex (1,4,5),true,(210377/500000)⟩⟩,
   .regular ⟨.polynomial 54,[9, 39, 205],⟨areaIndex (1,4,9),true,(7143/20000)⟩⟩, .regular ⟨.polynomial 22,[21, 218, 213],⟨areaIndex (2,3,4),true,(352247/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 217, 51],⟨areaIndex (2,4,5),true,(427461/1000000)⟩⟩, .regular ⟨.polynomial 23,[24, 212, 18],⟨areaIndex (3,5,7),true,(327713/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[211, 209, 18],⟨areaIndex (4,7,9),true,(282081/1000000)⟩⟩, .support 61 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [218, 12] ⟨areaIndex (0,3,4),true,(13567/100000)⟩,
   .regular ⟨.polynomial 24,[30],⟨areaIndex (1,2,5),true,(109447/1000000)⟩⟩, .regular ⟨.polynomial 25,[40],⟨areaIndex (3,4,5),false,(34533/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(34533/125000)⟩, ⟨areaIndex (1,2,5),true,(109447/1000000)⟩, ⟨areaIndex (0,3,4),true,(13567/100000)⟩,
   ⟨areaIndex (4,7,9),true,(282081/1000000)⟩, ⟨areaIndex (3,5,7),true,(327713/1000000)⟩, ⟨areaIndex (2,4,5),true,(427461/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(352247/1000000)⟩, ⟨areaIndex (1,4,9),true,(7143/20000)⟩, ⟨areaIndex (1,4,5),true,(210377/500000)⟩,
   ⟨areaIndex (0,3,7),true,(320613/1000000)⟩, ⟨areaIndex (0,2,9),true,(364771/1000000)⟩, ⟨areaIndex (0,2,8),true,(35787/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 26,[6],⟨areaIndex (2,4,5),false,(647753/1000000)⟩⟩, .regular ⟨.polynomial 26,[6],⟨areaIndex (2,3,4),false,(572539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[214, 23, 11, 52, 247, 10, 224],⟨areaIndex (4,5,7),true,(106173/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[215, 33, 250, 16, 261, 213],⟨areaIndex (0,2,8),false,(19799/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[215, 236, 29, 54, 15, 49, 229],⟨areaIndex (2,7,8),true,(62793/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[216, 237, 30, 55, 15, 241, 40],⟨areaIndex (2,7,9),true,(43759/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[20, 57, 30, 56, 49, 38, 34],⟨areaIndex (2,3,7),true,(45923/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[217, 35, 254, 18, 34, 48],⟨areaIndex (3,5,8),true,(96331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 3, 32, 27, 254, 235, 224],⟨areaIndex (3,7,9),true,(32467/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[24, 226, 33, 256, 53, 30],⟨areaIndex (1,3,8),true,(80319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[25, 227, 34, 257, 53, 3],⟨areaIndex (2,3,8),true,(33741/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[9, 231, 236, 0, 249, 32, 243],⟨areaIndex (1,7,8),true,(13779/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(13779/125000)⟩, ⟨areaIndex (2,3,8),true,(33741/200000)⟩, ⟨areaIndex (1,3,8),true,(80319/500000)⟩,
   ⟨areaIndex (3,7,9),true,(32467/250000)⟩, ⟨areaIndex (3,5,8),true,(96331/1000000)⟩, ⟨areaIndex (2,3,7),true,(45923/200000)⟩,
   ⟨areaIndex (2,7,9),true,(43759/250000)⟩, ⟨areaIndex (2,7,8),true,(62793/500000)⟩, ⟨areaIndex (0,2,8),false,(19799/31250)⟩,
   ⟨areaIndex (4,5,7),true,(106173/500000)⟩, ⟨areaIndex (2,3,4),false,(572539/1000000)⟩, ⟨areaIndex (2,4,5),false,(647753/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[190, 16, 235, 5, 270, 56, 268],⟨areaIndex (0,1,7),true,(4879/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 10, 236, 31, 11, 13],⟨areaIndex (3,4,7),false,(430949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 11, 237, 32, 192, 236],⟨areaIndex (3,5,7),false,(36351/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 230, 232, 235, 46, 22, 35],⟨areaIndex (1,8,9),true,(34101/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 231, 233, 236, 243, 51, 10],⟨areaIndex (2,8,9),true,(165669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 40, 234, 9, 49, 18, 255],⟨areaIndex (1,2,8),true,(99561/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 235],⟨areaIndex (0,1,3),true,(355041/500000)⟩⟩, .regular ⟨.polynomial 28,[14, 236],⟨areaIndex (0,2,3),true,(181359/250000)⟩⟩,
   .regular ⟨.polynomial 30,[15, 237],⟨areaIndex (2,3,5),true,(181359/250000)⟩⟩, .regular ⟨.polynomial 0,[233, 8, 42],⟨areaIndex (0,3,7),false,(525261/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[234, 9, 31],⟨areaIndex (1,3,7),false,(201869/500000)⟩⟩, .regular ⟨.polynomial 31,[13, 40, 243],⟨areaIndex (1,3,4),true,(352721/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(352721/1000000)⟩, ⟨areaIndex (1,3,7),false,(201869/500000)⟩, ⟨areaIndex (0,3,7),false,(525261/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(181359/250000)⟩, ⟨areaIndex (0,2,3),true,(181359/250000)⟩, ⟨areaIndex (0,1,3),true,(355041/500000)⟩,
   ⟨areaIndex (1,2,8),true,(99561/1000000)⟩, ⟨areaIndex (2,8,9),true,(165669/1000000)⟩, ⟨areaIndex (1,8,9),true,(34101/200000)⟩,
   ⟨areaIndex (3,5,7),false,(36351/62500)⟩, ⟨areaIndex (3,4,7),false,(430949/1000000)⟩, ⟨areaIndex (0,1,7),true,(4879/31250)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 32,[41, 8, 237],⟨areaIndex (1,4,9),true,(90647/250000)⟩⟩, .regular ⟨.polynomial 33,[14, 250, 245],⟨areaIndex (2,3,4),true,(70941/200000)⟩⟩,
   .regular ⟨.polynomial 34,[44, 249, 23],⟨areaIndex (2,4,5),true,(43519/100000)⟩⟩, .regular ⟨.polynomial 35,[252, 10, 240],⟨areaIndex (2,4,9),true,(351669/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[251, 22, 44],⟨areaIndex (2,5,9),true,(378497/1000000)⟩⟩, .regular ⟨.polynomial 55,[21, 246, 52],⟨areaIndex (3,5,7),true,(328373/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[62, 262, 268, 6, 7],⟨areaIndex (1,2,4),true,(106459/1000000)⟩⟩, .regular ⟨.polynomial 4,[289, 258, 11, 267, 239],⟨areaIndex (1,2,3),true,(4387/40000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 259, 278, 0, 242],⟨areaIndex (1,3,9),true,(53731/500000)⟩⟩, .regular ⟨.polynomial 38,[14, 250, 280, 54, 11],⟨areaIndex (1,3,8),true,(160973/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[61, 23, 281, 13, 244],⟨areaIndex (3,5,8),true,(12103/125000)⟩⟩, .regular ⟨.polynomial 7,[15, 252, 282, 28, 13],⟨areaIndex (2,3,8),true,(21137/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(21137/125000)⟩, ⟨areaIndex (3,5,8),true,(12103/125000)⟩, ⟨areaIndex (1,3,8),true,(160973/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(53731/500000)⟩, ⟨areaIndex (1,2,3),true,(4387/40000)⟩, ⟨areaIndex (1,2,4),true,(106459/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(328373/1000000)⟩, ⟨areaIndex (2,5,9),true,(378497/1000000)⟩, ⟨areaIndex (2,4,9),true,(351669/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(43519/100000)⟩, ⟨areaIndex (2,3,4),true,(70941/200000)⟩, ⟨areaIndex (1,4,9),true,(90647/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 39,[288, 258, 281, 15, 35],⟨areaIndex (0,3,5),true,(23501/200000)⟩⟩, .regular ⟨.polynomial 63,[6, 284, 262, 18, 19, 39, 247],⟨areaIndex (1,4,8),true,(19893/200000)⟩⟩,
   .regular ⟨.polynomial 56,[39, 47, 261, 19, 276, 1, 248],⟨areaIndex (1,5,7),true,(1947/15625)⟩⟩, .regular ⟨.polynomial 40,[13, 282, 261, 58, 12, 48, 217],⟨areaIndex (0,4,7),true,(200393/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[49, 265, 257, 52, 287, 58, 38],⟨areaIndex (0,7,8),true,(141673/1000000)⟩⟩, .regular ⟨.polynomial 14,[11, 266, 258, 14, 6, 59, 39],⟨areaIndex (5,7,8),true,(145987/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[259, 14, 258, 60, 33, 267, 40],⟨areaIndex (7,8,9),true,(99309/1000000)⟩⟩, .regular ⟨.polynomial 17,[19, 266, 264, 44, 275, 22, 42],⟨areaIndex (1,3,7),true,(40387/200000)⟩⟩,
   .regular ⟨.polynomial 42,[276, 15, 47, 45, 19, 267, 43],⟨areaIndex (1,7,9),true,(154061/1000000)⟩⟩, .regular ⟨.polynomial 43,[26, 268, 8, 283, 301, 38, 252],⟨areaIndex (0,2,7),true,(49919/500000)⟩⟩,
   .regular ⟨.polynomial 18,[304, 267, 14, 6, 26, 278, 258],⟨areaIndex (2,4,7),true,(65527/500000)⟩⟩, .regular ⟨.polynomial 52,[26, 288, 10, 41, 299, 38, 257],⟨areaIndex (5,7,9),true,(4453/40000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(4453/40000)⟩, ⟨areaIndex (2,4,7),true,(65527/500000)⟩, ⟨areaIndex (0,2,7),true,(49919/500000)⟩,
   ⟨areaIndex (1,7,9),true,(154061/1000000)⟩, ⟨areaIndex (1,3,7),true,(40387/200000)⟩, ⟨areaIndex (7,8,9),true,(99309/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(145987/1000000)⟩, ⟨areaIndex (0,7,8),true,(141673/1000000)⟩, ⟨areaIndex (0,4,7),true,(200393/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(1947/15625)⟩, ⟨areaIndex (1,4,8),true,(19893/200000)⟩, ⟨areaIndex (0,3,5),true,(23501/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 45,[260, 35, 4],⟨areaIndex (0,3,7),false,(32651/62500)⟩⟩, .regular ⟨.polynomial 58,[261, 296, 15],⟨areaIndex (0,1,8),false,(313253/500000)⟩⟩,
   .regular ⟨.polynomial 46,[37, 9, 38],⟨areaIndex (0,1,8),true,(408033/1000000)⟩⟩, .regular ⟨.polynomial 53,[5, 11, 4],⟨areaIndex (0,2,4),true,(86257/200000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 11, 47],⟨areaIndex (0,2,8),true,(367097/1000000)⟩⟩, .regular ⟨.polynomial 48,[7, 294, 47],⟨areaIndex (0,2,9),true,(183937/500000)⟩⟩,
   .regular ⟨.polynomial 21,[301, 13, 271],⟨areaIndex (0,3,7),true,(327673/1000000)⟩⟩, .regular ⟨.polynomial 59,[287, 16, 52],⟨areaIndex (1,4,5),true,(214977/500000)⟩⟩,
   .regular ⟨.polynomial 54,[18, 40, 269],⟨areaIndex (1,4,9),true,(36297/100000)⟩⟩, .regular ⟨.polynomial 22,[21, 282, 277],⟨areaIndex (2,3,4),true,(44387/125000)⟩⟩,
   .regular ⟨.polynomial 49,[11, 281, 55],⟨areaIndex (2,4,5),true,(1091/2500)⟩⟩, .regular ⟨.polynomial 23,[24, 276, 17],⟨areaIndex (3,5,7),true,(335811/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(335811/1000000)⟩, ⟨areaIndex (2,4,5),true,(1091/2500)⟩, ⟨areaIndex (2,3,4),true,(44387/125000)⟩,
   ⟨areaIndex (1,4,9),true,(36297/100000)⟩, ⟨areaIndex (1,4,5),true,(214977/500000)⟩, ⟨areaIndex (0,3,7),true,(327673/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(183937/500000)⟩, ⟨areaIndex (0,2,8),true,(367097/1000000)⟩, ⟨areaIndex (0,2,4),true,(86257/200000)⟩,
   ⟨areaIndex (0,1,8),true,(408033/1000000)⟩, ⟨areaIndex (0,1,8),false,(313253/500000)⟩, ⟨areaIndex (0,3,7),false,(32651/62500)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 60,[275, 273, 17],⟨areaIndex (4,7,9),true,(285309/1000000)⟩⟩, .support 61 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [282, 12] ⟨areaIndex (0,3,4),true,(68261/500000)⟩,
   .regular ⟨.polynomial 24,[30],⟨areaIndex (1,2,5),true,(4387/40000)⟩⟩, .regular ⟨.polynomial 25,[42],⟨areaIndex (3,4,5),false,(68641/250000)⟩⟩,
   .regular ⟨.polynomial 26,[6],⟨areaIndex (2,4,5),false,(80613/125000)⟩⟩, .regular ⟨.polynomial 26,[6],⟨areaIndex (2,3,4),false,(1409/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[278, 22, 11, 53, 311, 10, 288],⟨areaIndex (4,5,7),true,(109199/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[279, 33, 314, 16, 325, 277],⟨areaIndex (0,2,8),false,(630049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[279, 300, 28, 55, 15, 50, 293],⟨areaIndex (2,7,8),true,(63423/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[280, 301, 29, 56, 15, 305, 41],⟨areaIndex (2,7,9),true,(176271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[20, 58, 29, 57, 50, 38, 34],⟨areaIndex (2,3,7),true,(29103/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[281, 35, 318, 18, 34, 50],⟨areaIndex (3,5,8),true,(48559/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(48559/500000)⟩, ⟨areaIndex (2,3,7),true,(29103/125000)⟩, ⟨areaIndex (2,7,9),true,(176271/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(63423/500000)⟩, ⟨areaIndex (0,2,8),false,(630049/1000000)⟩, ⟨areaIndex (4,5,7),true,(109199/500000)⟩,
   ⟨areaIndex (2,3,4),false,(1409/2500)⟩, ⟨areaIndex (2,4,5),false,(80613/125000)⟩, ⟨areaIndex (3,4,5),false,(68641/250000)⟩,
   ⟨areaIndex (1,2,5),true,(4387/40000)⟩, ⟨areaIndex (0,3,4),true,(68261/500000)⟩, ⟨areaIndex (4,7,9),true,(285309/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 3, 31, 26, 318, 299, 288],⟨areaIndex (3,7,9),true,(65223/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[24, 290, 32, 320, 54, 29],⟨areaIndex (1,3,8),true,(40589/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[25, 291, 33, 321, 54, 3],⟨areaIndex (2,3,8),true,(42647/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[9, 295, 300, 0, 313, 31, 307],⟨areaIndex (1,7,8),true,(4439/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[254, 16, 299, 5, 334, 57, 332],⟨areaIndex (0,1,7),true,(156273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 10, 300, 30, 11, 13],⟨areaIndex (3,4,7),false,(423589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 11, 301, 31, 256, 300],⟨areaIndex (3,5,7),false,(578477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 294, 296, 299, 46, 22, 34],⟨areaIndex (1,8,9),true,(17379/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 295, 297, 300, 307, 52, 10],⟨areaIndex (2,8,9),true,(168073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 39, 298, 9, 49, 18, 319],⟨areaIndex (1,2,8),true,(6243/62500)⟩⟩,
   .regular ⟨.polynomial 27,[6, 299],⟨areaIndex (0,1,3),true,(28433/40000)⟩⟩, .regular ⟨.polynomial 28,[14, 300],⟨areaIndex (0,2,3),true,(90837/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(90837/125000)⟩, ⟨areaIndex (0,1,3),true,(28433/40000)⟩, ⟨areaIndex (1,2,8),true,(6243/62500)⟩,
   ⟨areaIndex (2,8,9),true,(168073/1000000)⟩, ⟨areaIndex (1,8,9),true,(17379/100000)⟩, ⟨areaIndex (3,5,7),false,(578477/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(423589/1000000)⟩, ⟨areaIndex (0,1,7),true,(156273/1000000)⟩, ⟨areaIndex (1,7,8),true,(4439/40000)⟩,
   ⟨areaIndex (2,3,8),true,(42647/250000)⟩, ⟨areaIndex (1,3,8),true,(40589/250000)⟩, ⟨areaIndex (3,7,9),true,(65223/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 30,[15, 301],⟨areaIndex (2,3,5),true,(90837/125000)⟩⟩, .regular ⟨.polynomial 0,[297, 8, 41],⟨areaIndex (0,3,7),false,(522271/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[298, 9, 31],⟨areaIndex (1,3,7),false,(396533/1000000)⟩⟩, .regular ⟨.polynomial 31,[13, 49, 307],⟨areaIndex (1,3,4),true,(354821/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[50, 8, 301],⟨areaIndex (1,4,9),true,(73251/200000)⟩⟩, .regular ⟨.polynomial 33,[14, 314, 309],⟨areaIndex (2,3,4),true,(89147/250000)⟩⟩,
   .regular ⟨.polynomial 34,[43, 313, 23],⟨areaIndex (2,4,5),true,(110613/250000)⟩⟩, .regular ⟨.polynomial 35,[316, 10, 304],⟨areaIndex (2,4,9),true,(354073/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[315, 22, 44],⟨areaIndex (2,5,9),true,(95149/250000)⟩⟩, .regular ⟨.polynomial 55,[21, 310, 51],⟨areaIndex (3,5,7),true,(67221/200000)⟩⟩,
   .regular ⟨.polynomial 62,[62, 326, 332, 6, 7],⟨areaIndex (1,2,4),true,(108939/1000000)⟩⟩, .regular ⟨.polynomial 4,[353, 322, 11, 331, 303],⟨areaIndex (1,2,3),true,(109843/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(109843/1000000)⟩, ⟨areaIndex (1,2,4),true,(108939/1000000)⟩, ⟨areaIndex (3,5,7),true,(67221/200000)⟩,
   ⟨areaIndex (2,5,9),true,(95149/250000)⟩, ⟨areaIndex (2,4,9),true,(354073/1000000)⟩, ⟨areaIndex (2,4,5),true,(110613/250000)⟩,
   ⟨areaIndex (2,3,4),true,(89147/250000)⟩, ⟨areaIndex (1,4,9),true,(73251/200000)⟩, ⟨areaIndex (1,3,4),true,(354821/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(396533/1000000)⟩, ⟨areaIndex (0,3,7),false,(522271/1000000)⟩, ⟨areaIndex (2,3,5),true,(90837/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 6,[13, 323, 342, 0, 306],⟨areaIndex (1,3,9),true,(107591/1000000)⟩⟩, .regular ⟨.polynomial 38,[14, 314, 344, 53, 11],⟨areaIndex (1,3,8),true,(162533/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[61, 23, 345, 13, 308],⟨areaIndex (3,5,8),true,(97443/1000000)⟩⟩, .regular ⟨.polynomial 7,[15, 316, 346, 28, 13],⟨areaIndex (2,3,8),true,(8543/50000)⟩⟩,
   .regular ⟨.polynomial 39,[352, 322, 345, 15, 35],⟨areaIndex (0,3,5),true,(59103/500000)⟩⟩, .regular ⟨.polynomial 10,[6, 46, 333, 17, 339, 39, 313],⟨areaIndex (2,4,7),true,(65859/500000)⟩⟩,
   .regular ⟨.polynomial 63,[7, 349, 327, 19, 20, 40, 312],⟨areaIndex (1,4,8),true,(49971/500000)⟩⟩, .regular ⟨.polynomial 56,[40, 48, 326, 20, 341, 2, 313],⟨areaIndex (1,5,7),true,(1257/10000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 347, 326, 58, 13, 49, 282],⟨areaIndex (0,4,7),true,(41329/200000)⟩⟩, .regular ⟨.polynomial 13,[50, 330, 322, 53, 352, 3, 39],⟨areaIndex (0,7,8),true,(146971/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 331, 323, 15, 7, 4, 40],⟨areaIndex (5,7,8),true,(151243/1000000)⟩⟩, .regular ⟨.polynomial 57,[324, 15, 323, 5, 34, 332, 41],⟨areaIndex (7,8,9),true,(20337/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(20337/200000)⟩, ⟨areaIndex (5,7,8),true,(151243/1000000)⟩, ⟨areaIndex (0,7,8),true,(146971/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(41329/200000)⟩, ⟨areaIndex (1,5,7),true,(1257/10000)⟩, ⟨areaIndex (1,4,8),true,(49971/500000)⟩,
   ⟨areaIndex (2,4,7),true,(65859/500000)⟩, ⟨areaIndex (0,3,5),true,(59103/500000)⟩, ⟨areaIndex (2,3,8),true,(8543/50000)⟩,
   ⟨areaIndex (3,5,8),true,(97443/1000000)⟩, ⟨areaIndex (1,3,8),true,(162533/1000000)⟩, ⟨areaIndex (1,3,9),true,(107591/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 17,[20, 331, 329, 45, 340, 23, 43],⟨areaIndex (1,3,7),true,(20341/100000)⟩⟩, .regular ⟨.polynomial 42,[341, 16, 48, 46, 20, 332, 44],⟨areaIndex (1,7,9),true,(78111/500000)⟩⟩,
   .regular ⟨.polynomial 43,[27, 333, 9, 348, 366, 39, 317],⟨areaIndex (0,2,7),true,(100277/1000000)⟩⟩, .regular ⟨.polynomial 18,[369, 332, 15, 6, 27, 343, 323],⟨areaIndex (2,4,7),true,(26401/200000)⟩⟩,
   .regular ⟨.polynomial 52,[27, 353, 11, 42, 364, 39, 322],⟨areaIndex (5,7,9),true,(55907/500000)⟩⟩, .regular ⟨.polynomial 45,[325, 36, 4],⟨areaIndex (0,3,7),false,(130199/250000)⟩⟩,
   .regular ⟨.polynomial 58,[326, 361, 16],⟨areaIndex (0,1,8),false,(312473/500000)⟩⟩, .regular ⟨.polynomial 46,[38, 9, 39],⟨areaIndex (0,1,8),true,(414219/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[5, 11, 4],⟨areaIndex (0,2,4),true,(438927/1000000)⟩⟩, .regular ⟨.polynomial 20,[6, 11, 48],⟨areaIndex (0,2,8),true,(187047/500000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 359, 48],⟨areaIndex (0,2,9),true,(92387/250000)⟩⟩, .regular ⟨.polynomial 21,[366, 13, 336],⟨areaIndex (0,3,7),true,(332971/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(332971/1000000)⟩, ⟨areaIndex (0,2,9),true,(92387/250000)⟩, ⟨areaIndex (0,2,8),true,(187047/500000)⟩,
   ⟨areaIndex (0,2,4),true,(438927/1000000)⟩, ⟨areaIndex (0,1,8),true,(414219/1000000)⟩, ⟨areaIndex (0,1,8),false,(312473/500000)⟩,
   ⟨areaIndex (0,3,7),false,(130199/250000)⟩, ⟨areaIndex (5,7,9),true,(55907/500000)⟩, ⟨areaIndex (2,4,7),true,(26401/200000)⟩,
   ⟨areaIndex (0,2,7),true,(100277/1000000)⟩, ⟨areaIndex (1,7,9),true,(78111/500000)⟩, ⟨areaIndex (1,3,7),true,(20341/100000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 59,[352, 16, 53],⟨areaIndex (1,4,5),true,(218549/500000)⟩⟩, .regular ⟨.polynomial 54,[18, 41, 334],⟨areaIndex (1,4,9),true,(91683/250000)⟩⟩,
   .regular ⟨.polynomial 22,[22, 347, 342],⟨areaIndex (2,3,4),true,(17843/50000)⟩⟩, .regular ⟨.polynomial 49,[11, 346, 56],⟨areaIndex (2,4,5),true,(443403/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[25, 341, 17],⟨areaIndex (3,5,7),true,(170843/500000)⟩⟩, .regular ⟨.polynomial 60,[340, 338, 17],⟨areaIndex (4,7,9),true,(57537/200000)⟩⟩,
   .support 61 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [347, 12] ⟨areaIndex (0,3,4),true,(34241/250000)⟩, .regular ⟨.polynomial 24,[31],⟨areaIndex (1,2,5),true,(109843/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[43],⟨areaIndex (3,4,5),false,(34163/125000)⟩⟩, .regular ⟨.polynomial 26,[6],⟨areaIndex (2,4,5),false,(32157/50000)⟩⟩,
   .regular ⟨.polynomial 26,[6],⟨areaIndex (2,3,4),false,(556597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[343, 22, 11, 54, 376, 10, 353],⟨areaIndex (4,5,7),true,(223127/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(223127/1000000)⟩, ⟨areaIndex (2,3,4),false,(556597/1000000)⟩, ⟨areaIndex (2,4,5),false,(32157/50000)⟩,
   ⟨areaIndex (3,4,5),false,(34163/125000)⟩, ⟨areaIndex (1,2,5),true,(109843/1000000)⟩, ⟨areaIndex (0,3,4),true,(34241/250000)⟩,
   ⟨areaIndex (4,7,9),true,(57537/200000)⟩, ⟨areaIndex (3,5,7),true,(170843/500000)⟩, ⟨areaIndex (2,4,5),true,(443403/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(17843/50000)⟩, ⟨areaIndex (1,4,9),true,(91683/250000)⟩, ⟨areaIndex (1,4,5),true,(218549/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[344, 34, 379, 16, 390, 342],⟨areaIndex (0,2,8),false,(78557/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[344, 365, 28, 56, 15, 51, 358],⟨areaIndex (2,7,8),true,(25561/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[345, 366, 29, 57, 15, 370, 42],⟨areaIndex (2,7,9),true,(176989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[20, 59, 29, 58, 51, 39, 35],⟨areaIndex (2,3,7),true,(117319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[346, 36, 383, 18, 35, 51],⟨areaIndex (3,5,8),true,(24403/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 3, 31, 26, 383, 364, 353],⟨areaIndex (3,7,9),true,(5233/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[24, 355, 32, 385, 55, 29],⟨areaIndex (1,3,8),true,(163257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[25, 356, 33, 386, 55, 3],⟨areaIndex (2,3,8),true,(42917/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[9, 360, 365, 0, 378, 31, 372],⟨areaIndex (1,7,8),true,(13931/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[319, 16, 364, 5, 399, 58, 397],⟨areaIndex (0,1,7),true,(156349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 10, 365, 30, 11, 13],⟨areaIndex (3,4,7),false,(208983/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[0, 358, 360, 363, 47, 48, 381],⟨areaIndex (1,2,8),true,(50147/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(50147/500000)⟩, ⟨areaIndex (3,4,7),false,(208983/500000)⟩, ⟨areaIndex (0,1,7),true,(156349/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(13931/125000)⟩, ⟨areaIndex (2,3,8),true,(42917/250000)⟩, ⟨areaIndex (1,3,8),true,(163257/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(5233/40000)⟩, ⟨areaIndex (3,5,8),true,(24403/250000)⟩, ⟨areaIndex (2,3,7),true,(117319/500000)⟩,
   ⟨areaIndex (2,7,9),true,(176989/1000000)⟩, ⟨areaIndex (2,7,8),true,(25561/200000)⟩, ⟨areaIndex (0,2,8),false,(78557/125000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 359, 361, 364, 47, 22, 34],⟨areaIndex (1,8,9),true,(22009/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 360, 362, 365, 372, 53, 10],⟨areaIndex (2,8,9),true,(84889/500000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 363],⟨areaIndex (0,1,3),true,(355649/500000)⟩⟩, .regular ⟨.polynomial 28,[13, 364],⟨areaIndex (0,2,3),true,(145531/200000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 365],⟨areaIndex (2,3,5),true,(145531/200000)⟩⟩, .regular ⟨.polynomial 0,[361, 7, 40],⟨areaIndex (0,3,7),false,(6509/12500)⟩⟩,
   .regular ⟨.polynomial 0,[362, 8, 30],⟨areaIndex (1,3,7),false,(391159/1000000)⟩⟩, .regular ⟨.polynomial 31,[12, 48, 371],⟨areaIndex (1,3,4),true,(356199/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[49, 7, 365],⟨areaIndex (1,4,9),true,(184507/500000)⟩⟩, .regular ⟨.polynomial 33,[13, 378, 373],⟨areaIndex (2,3,4),true,(89417/250000)⟩⟩,
   .regular ⟨.polynomial 34,[42, 377, 22],⟨areaIndex (2,4,5),true,(112033/250000)⟩⟩, .regular ⟨.polynomial 35,[380, 9, 368],⟨areaIndex (2,4,9),true,(177889/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(177889/500000)⟩, ⟨areaIndex (2,4,5),true,(112033/250000)⟩, ⟨areaIndex (2,3,4),true,(89417/250000)⟩,
   ⟨areaIndex (1,4,9),true,(184507/500000)⟩, ⟨areaIndex (1,3,4),true,(356199/1000000)⟩, ⟨areaIndex (1,3,7),false,(391159/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(6509/12500)⟩, ⟨areaIndex (2,3,5),true,(145531/200000)⟩, ⟨areaIndex (0,2,3),true,(145531/200000)⟩,
   ⟨areaIndex (0,1,3),true,(355649/500000)⟩, ⟨areaIndex (2,8,9),true,(84889/500000)⟩, ⟨areaIndex (1,8,9),true,(22009/125000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 36,[379, 21, 43],⟨areaIndex (2,5,9),true,(381803/1000000)⟩⟩, .regular ⟨.polynomial 55,[20, 374, 50],⟨areaIndex (3,5,7),true,(68371/200000)⟩⟩,
   .regular ⟨.polynomial 62,[62, 390, 396, 6, 7],⟨areaIndex (1,2,4),true,(110803/1000000)⟩⟩, .regular ⟨.polynomial 4,[417, 386, 11, 395, 367],⟨areaIndex (1,2,3),true,(27493/250000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 387, 406, 0, 370],⟨areaIndex (1,3,9),true,(673/6250)⟩⟩, .regular ⟨.polynomial 38,[14, 378, 408, 52, 11],⟨areaIndex (1,3,8),true,(32673/200000)⟩⟩,
   .regular ⟨.polynomial 51,[61, 22, 409, 13, 372],⟨areaIndex (3,5,8),true,(97817/1000000)⟩⟩, .regular ⟨.polynomial 7,[15, 380, 410, 27, 13],⟨areaIndex (2,3,8),true,(21483/125000)⟩⟩,
   .regular ⟨.polynomial 39,[416, 386, 409, 15, 34],⟨areaIndex (0,3,5),true,(118669/1000000)⟩⟩, .regular ⟨.polynomial 10,[6, 45, 397, 17, 403, 38, 377],⟨areaIndex (2,4,7),true,(133227/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[7, 413, 391, 19, 22, 39, 376],⟨areaIndex (1,4,8),true,(20059/200000)⟩⟩, .regular ⟨.polynomial 56,[39, 47, 390, 20, 405, 2, 377],⟨areaIndex (1,5,7),true,(25301/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(25301/200000)⟩, ⟨areaIndex (1,4,8),true,(20059/200000)⟩, ⟨areaIndex (2,4,7),true,(133227/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(118669/1000000)⟩, ⟨areaIndex (2,3,8),true,(21483/125000)⟩, ⟨areaIndex (3,5,8),true,(97817/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(32673/200000)⟩, ⟨areaIndex (1,3,9),true,(673/6250)⟩, ⟨areaIndex (1,2,3),true,(27493/250000)⟩,
   ⟨areaIndex (1,2,4),true,(110803/1000000)⟩, ⟨areaIndex (3,5,7),true,(68371/200000)⟩, ⟨areaIndex (2,5,9),true,(381803/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 40,[14, 411, 390, 57, 13, 48, 346],⟨areaIndex (0,4,7),true,(21147/100000)⟩⟩, .regular ⟨.polynomial 13,[49, 394, 386, 52, 416, 3, 38],⟨areaIndex (0,7,8),true,(75617/500000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 395, 387, 15, 7, 4, 39],⟨areaIndex (5,7,8),true,(155409/1000000)⟩⟩, .regular ⟨.polynomial 57,[388, 15, 387, 5, 33, 396, 40],⟨areaIndex (7,8,9),true,(20713/200000)⟩⟩,
   .regular ⟨.polynomial 17,[20, 395, 393, 44, 404, 23, 42],⟨areaIndex (1,3,7),true,(204379/1000000)⟩⟩, .regular ⟨.polynomial 42,[405, 16, 47, 45, 20, 396, 43],⟨areaIndex (1,7,9),true,(19713/125000)⟩⟩,
   .regular ⟨.polynomial 43,[27, 397, 9, 412, 430, 38, 381],⟨areaIndex (0,2,7),true,(100537/1000000)⟩⟩, .regular ⟨.polynomial 52,[26, 416, 10, 40, 427, 37, 385],⟨areaIndex (5,7,9),true,(56069/500000)⟩⟩,
   .regular ⟨.polynomial 45,[388, 34, 3],⟨areaIndex (0,3,7),false,(519751/1000000)⟩⟩, .regular ⟨.polynomial 58,[389, 424, 15],⟨areaIndex (0,1,8),false,(312057/500000)⟩⟩,
   .regular ⟨.polynomial 46,[36, 8, 37],⟨areaIndex (0,1,8),true,(419031/1000000)⟩⟩, .regular ⟨.polynomial 53,[4, 10, 13],⟨areaIndex (0,2,4),true,(222617/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(222617/500000)⟩, ⟨areaIndex (0,1,8),true,(419031/1000000)⟩, ⟨areaIndex (0,1,8),false,(312057/500000)⟩,
   ⟨areaIndex (0,3,7),false,(519751/1000000)⟩, ⟨areaIndex (5,7,9),true,(56069/500000)⟩, ⟨areaIndex (0,2,7),true,(100537/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(19713/125000)⟩, ⟨areaIndex (1,3,7),true,(204379/1000000)⟩, ⟨areaIndex (7,8,9),true,(20713/200000)⟩,
   ⟨areaIndex (5,7,8),true,(155409/1000000)⟩, ⟨areaIndex (0,7,8),true,(75617/500000)⟩, ⟨areaIndex (0,4,7),true,(21147/100000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 20,[5, 10, 46],⟨areaIndex (0,2,8),true,(47447/125000)⟩⟩, .regular ⟨.polynomial 48,[6, 422, 46],⟨areaIndex (0,2,9),true,(185263/500000)⟩⟩,
   .regular ⟨.polynomial 21,[429, 12, 399],⟨areaIndex (0,3,7),true,(168617/500000)⟩⟩, .regular ⟨.polynomial 59,[415, 15, 51],⟨areaIndex (1,4,5),true,(55329/125000)⟩⟩,
   .regular ⟨.polynomial 54,[17, 39, 397],⟨areaIndex (1,4,9),true,(369367/1000000)⟩⟩, .regular ⟨.polynomial 22,[21, 410, 405],⟨areaIndex (2,3,4),true,(44733/125000)⟩⟩,
   .regular ⟨.polynomial 49,[20, 409, 54],⟨areaIndex (2,4,5),true,(224677/500000)⟩⟩, .regular ⟨.polynomial 23,[24, 404, 16],⟨areaIndex (3,5,7),true,(173113/500000)⟩⟩,
   .regular ⟨.polynomial 60,[403, 401, 16],⟨areaIndex (4,7,9),true,(57913/200000)⟩⟩, .support 61 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [410, 12] ⟨areaIndex (0,3,4),true,(137249/1000000)⟩,
   .regular ⟨.polynomial 24,[30],⟨areaIndex (1,2,5),true,(27493/250000)⟩⟩, .regular ⟨.polynomial 25,[42],⟨areaIndex (3,4,5),false,(54469/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(54469/200000)⟩, ⟨areaIndex (1,2,5),true,(27493/250000)⟩, ⟨areaIndex (0,3,4),true,(137249/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(57913/200000)⟩, ⟨areaIndex (3,5,7),true,(173113/500000)⟩, ⟨areaIndex (2,4,5),true,(224677/500000)⟩,
   ⟨areaIndex (2,3,4),true,(44733/125000)⟩, ⟨areaIndex (1,4,9),true,(369367/1000000)⟩, ⟨areaIndex (1,4,5),true,(55329/125000)⟩,
   ⟨areaIndex (0,3,7),true,(168617/500000)⟩, ⟨areaIndex (0,2,9),true,(185263/500000)⟩, ⟨areaIndex (0,2,8),true,(47447/125000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 26,[6],⟨areaIndex (2,4,5),false,(80267/125000)⟩⟩, .regular ⟨.polynomial 26,[6],⟨areaIndex (2,3,4),false,(275323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[406, 21, 11, 52, 439, 10, 416],⟨areaIndex (4,5,7),true,(226913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[407, 33, 442, 16, 453, 405],⟨areaIndex (0,2,8),false,(313803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[407, 428, 27, 54, 15, 52, 421],⟨areaIndex (2,7,8),true,(128599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[408, 429, 28, 55, 15, 433, 41],⟨areaIndex (2,7,9),true,(88733/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[20, 57, 28, 56, 50, 38, 34],⟨areaIndex (2,3,7),true,(3684/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[409, 35, 446, 18, 34, 50],⟨areaIndex (3,5,8),true,(24483/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 3, 30, 25, 446, 427, 416],⟨areaIndex (3,7,9),true,(16389/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[24, 418, 31, 448, 54, 28],⟨areaIndex (1,3,8),true,(163843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[25, 419, 32, 449, 54, 3],⟨areaIndex (2,3,8),true,(43097/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[9, 423, 428, 0, 441, 30, 435],⟨areaIndex (1,7,8),true,(111811/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(111811/1000000)⟩, ⟨areaIndex (2,3,8),true,(43097/250000)⟩, ⟨areaIndex (1,3,8),true,(163843/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(16389/125000)⟩, ⟨areaIndex (3,5,8),true,(24483/250000)⟩, ⟨areaIndex (2,3,7),true,(3684/15625)⟩,
   ⟨areaIndex (2,7,9),true,(88733/500000)⟩, ⟨areaIndex (2,7,8),true,(128599/1000000)⟩, ⟨areaIndex (0,2,8),false,(313803/500000)⟩,
   ⟨areaIndex (4,5,7),true,(226913/1000000)⟩, ⟨areaIndex (2,3,4),false,(275323/500000)⟩, ⟨areaIndex (2,4,5),false,(80267/125000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[382, 16, 427, 5, 462, 57, 460],⟨areaIndex (0,1,7),true,(156397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 10, 428, 39, 11, 13],⟨areaIndex (3,4,7),false,(103289/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[0, 421, 423, 426, 46, 47, 444],⟨areaIndex (1,2,8),true,(100827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 422, 424, 427, 46, 22, 33],⟨areaIndex (1,8,9),true,(35569/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 423, 425, 428, 435, 52, 10],⟨areaIndex (2,8,9),true,(171163/1000000)⟩⟩, .regular ⟨.polynomial 27,[5, 426],⟨areaIndex (0,1,3),true,(711661/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[13, 427],⟨areaIndex (0,2,3),true,(728449/1000000)⟩⟩, .regular ⟨.polynomial 30,[14, 428],⟨areaIndex (2,3,5),true,(728449/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[424, 7, 39],⟨areaIndex (0,3,7),false,(519703/1000000)⟩⟩, .regular ⟨.polynomial 0,[425, 8, 30],⟨areaIndex (1,3,7),false,(12089/31250)⟩⟩,
   .regular ⟨.polynomial 31,[12, 47, 434],⟨areaIndex (1,3,4),true,(178569/500000)⟩⟩, .regular ⟨.polynomial 32,[48, 7, 428],⟨areaIndex (1,4,9),true,(18557/50000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(18557/50000)⟩, ⟨areaIndex (1,3,4),true,(178569/500000)⟩, ⟨areaIndex (1,3,7),false,(12089/31250)⟩,
   ⟨areaIndex (0,3,7),false,(519703/1000000)⟩, ⟨areaIndex (2,3,5),true,(728449/1000000)⟩, ⟨areaIndex (0,2,3),true,(728449/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(711661/1000000)⟩, ⟨areaIndex (2,8,9),true,(171163/1000000)⟩, ⟨areaIndex (1,8,9),true,(35569/200000)⟩,
   ⟨areaIndex (1,2,8),true,(100827/1000000)⟩, ⟨areaIndex (3,4,7),false,(103289/250000)⟩, ⟨areaIndex (0,1,7),true,(156397/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 33,[13, 441, 436],⟨areaIndex (2,3,4),true,(89597/250000)⟩⟩, .regular ⟨.polynomial 34,[51, 440, 22],⟨areaIndex (2,4,5),true,(22657/50000)⟩⟩,
   .regular ⟨.polynomial 35,[443, 9, 431],⟨areaIndex (2,4,9),true,(357163/1000000)⟩⟩, .regular ⟨.polynomial 36,[442, 21, 43],⟨areaIndex (2,5,9),true,(95651/250000)⟩⟩,
   .regular ⟨.polynomial 55,[20, 437, 49],⟨areaIndex (3,5,7),true,(346341/1000000)⟩⟩, .regular ⟨.polynomial 62,[61, 453, 459, 6, 7],⟨areaIndex (1,2,4),true,(22459/200000)⟩⟩,
   .regular ⟨.polynomial 4,[480, 449, 11, 458, 430],⟨areaIndex (1,2,3),true,(55039/500000)⟩⟩, .regular ⟨.polynomial 6,[13, 450, 469, 0, 433],⟨areaIndex (1,3,9),true,(431/4000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 441, 471, 51, 11],⟨areaIndex (1,3,8),true,(163923/1000000)⟩⟩, .regular ⟨.polynomial 51,[60, 22, 472, 13, 435],⟨areaIndex (3,5,8),true,(98083/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[15, 443, 473, 27, 13],⟨areaIndex (2,3,8),true,(86273/500000)⟩⟩, .regular ⟨.polynomial 39,[479, 449, 472, 15, 34],⟨areaIndex (0,3,5),true,(118969/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(118969/1000000)⟩, ⟨areaIndex (2,3,8),true,(86273/500000)⟩, ⟨areaIndex (3,5,8),true,(98083/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(163923/1000000)⟩, ⟨areaIndex (1,3,9),true,(431/4000)⟩, ⟨areaIndex (1,2,3),true,(55039/500000)⟩,
   ⟨areaIndex (1,2,4),true,(22459/200000)⟩, ⟨areaIndex (3,5,7),true,(346341/1000000)⟩, ⟨areaIndex (2,5,9),true,(95651/250000)⟩,
   ⟨areaIndex (2,4,9),true,(357163/1000000)⟩, ⟨areaIndex (2,4,5),true,(22657/50000)⟩, ⟨areaIndex (2,3,4),true,(89597/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 10,[6, 45, 460, 17, 466, 38, 440],⟨areaIndex (2,4,7),true,(134449/1000000)⟩⟩, .regular ⟨.polynomial 63,[7, 476, 454, 19, 22, 39, 439],⟨areaIndex (1,4,8),true,(503/5000)⟩⟩,
   .regular ⟨.polynomial 56,[39, 47, 453, 20, 468, 2, 440],⟨areaIndex (1,5,7),true,(63571/500000)⟩⟩, .regular ⟨.polynomial 40,[14, 474, 453, 56, 13, 48, 409],⟨areaIndex (0,4,7),true,(215539/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[49, 457, 449, 52, 479, 3, 38],⟨areaIndex (0,7,8),true,(7743/50000)⟩⟩, .regular ⟨.polynomial 14,[12, 458, 450, 15, 7, 4, 39],⟨areaIndex (5,7,8),true,(79487/500000)⟩⟩,
   .regular ⟨.polynomial 57,[451, 15, 450, 5, 33, 459, 40],⟨areaIndex (7,8,9),true,(105173/1000000)⟩⟩, .regular ⟨.polynomial 17,[20, 458, 456, 44, 467, 23, 42],⟨areaIndex (1,3,7),true,(102503/500000)⟩⟩,
   .regular ⟨.polynomial 42,[468, 16, 47, 45, 20, 459, 43],⟨areaIndex (1,7,9),true,(79377/500000)⟩⟩, .regular ⟨.polynomial 43,[27, 460, 9, 475, 493, 38, 444],⟨areaIndex (0,2,7),true,(100707/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[26, 479, 10, 40, 490, 37, 448],⟨areaIndex (5,7,9),true,(28093/250000)⟩⟩, .regular ⟨.polynomial 45,[451, 34, 3],⟨areaIndex (0,3,7),false,(129769/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(129769/250000)⟩, ⟨areaIndex (5,7,9),true,(28093/250000)⟩, ⟨areaIndex (0,2,7),true,(100707/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(79377/500000)⟩, ⟨areaIndex (1,3,7),true,(102503/500000)⟩, ⟨areaIndex (7,8,9),true,(105173/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(79487/500000)⟩, ⟨areaIndex (0,7,8),true,(7743/50000)⟩, ⟨areaIndex (0,4,7),true,(215539/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(63571/500000)⟩, ⟨areaIndex (1,4,8),true,(503/5000)⟩, ⟨areaIndex (2,4,7),true,(134449/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 58,[452, 487, 15],⟨areaIndex (0,1,8),false,(155889/250000)⟩⟩, .regular ⟨.polynomial 46,[36, 8, 37],⟨areaIndex (0,1,8),true,(105767/250000)⟩⟩,
   .regular ⟨.polynomial 53,[4, 10, 13],⟨areaIndex (0,2,4),true,(90139/200000)⟩⟩, .regular ⟨.polynomial 20,[5, 10, 46],⟨areaIndex (0,2,8),true,(192083/500000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 485, 46],⟨areaIndex (0,2,9),true,(371173/1000000)⟩⟩, .regular ⟨.polynomial 21,[492, 12, 462],⟨areaIndex (0,3,7),true,(17043/50000)⟩⟩,
   .regular ⟨.polynomial 59,[478, 15, 51],⟨areaIndex (1,4,5),true,(89411/200000)⟩⟩, .regular ⟨.polynomial 54,[17, 39, 460],⟨areaIndex (1,4,9),true,(74289/200000)⟩⟩,
   .regular ⟨.polynomial 22,[21, 473, 468],⟨areaIndex (2,3,4),true,(179273/500000)⟩⟩, .regular ⟨.polynomial 49,[20, 472, 54],⟨areaIndex (2,4,5),true,(227181/500000)⟩⟩,
   .regular ⟨.polynomial 23,[24, 467, 16],⟨areaIndex (3,5,7),true,(350057/1000000)⟩⟩, .regular ⟨.polynomial 60,[466, 464, 16],⟨areaIndex (4,7,9),true,(291173/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(291173/1000000)⟩, ⟨areaIndex (3,5,7),true,(350057/1000000)⟩, ⟨areaIndex (2,4,5),true,(227181/500000)⟩,
   ⟨areaIndex (2,3,4),true,(179273/500000)⟩, ⟨areaIndex (1,4,9),true,(74289/200000)⟩, ⟨areaIndex (1,4,5),true,(89411/200000)⟩,
   ⟨areaIndex (0,3,7),true,(17043/50000)⟩, ⟨areaIndex (0,2,9),true,(371173/1000000)⟩, ⟨areaIndex (0,2,8),true,(192083/500000)⟩,
   ⟨areaIndex (0,2,4),true,(90139/200000)⟩, ⟨areaIndex (0,1,8),true,(105767/250000)⟩, ⟨areaIndex (0,1,8),false,(155889/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.support 61 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [473, 12] ⟨areaIndex (0,3,4),true,(137433/1000000)⟩, .regular ⟨.polynomial 24,[30],⟨areaIndex (1,2,5),true,(55039/500000)⟩⟩,
   .regular ⟨.polynomial 25,[42],⟨areaIndex (3,4,5),false,(271551/1000000)⟩⟩, .regular ⟨.polynomial 26,[6],⟨areaIndex (2,4,5),false,(320727/500000)⟩⟩,
   .regular ⟨.polynomial 26,[6],⟨areaIndex (2,3,4),false,(272819/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[469, 21, 11, 52, 502, 10, 479],⟨areaIndex (4,5,7),true,(46013/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[470, 33, 505, 16, 516, 468],⟨areaIndex (0,2,8),false,(156759/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[470, 491, 27, 54, 15, 52, 484],⟨areaIndex (2,7,8),true,(129321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[471, 492, 28, 55, 15, 496, 41],⟨areaIndex (2,7,9),true,(177831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[20, 57, 28, 56, 50, 38, 34],⟨areaIndex (2,3,7),true,(236627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[472, 35, 509, 18, 34, 50],⟨areaIndex (3,5,8),true,(98161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 3, 30, 25, 509, 490, 479],⟨areaIndex (3,7,9),true,(821/6250)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(821/6250)⟩, ⟨areaIndex (3,5,8),true,(98161/1000000)⟩, ⟨areaIndex (2,3,7),true,(236627/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(177831/1000000)⟩, ⟨areaIndex (2,7,8),true,(129321/1000000)⟩, ⟨areaIndex (0,2,8),false,(156759/250000)⟩,
   ⟨areaIndex (4,5,7),true,(46013/200000)⟩, ⟨areaIndex (2,3,4),false,(272819/500000)⟩, ⟨areaIndex (2,4,5),false,(320727/500000)⟩,
   ⟨areaIndex (3,4,5),false,(271551/1000000)⟩, ⟨areaIndex (1,2,5),true,(55039/500000)⟩, ⟨areaIndex (0,3,4),true,(137433/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[24, 481, 31, 511, 54, 28],⟨areaIndex (1,3,8),true,(82117/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[25, 482, 32, 512, 54, 3],⟨areaIndex (2,3,8),true,(172907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[9, 486, 491, 0, 504, 30, 498],⟨areaIndex (1,7,8),true,(11209/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[445, 16, 490, 5, 525, 57, 523],⟨areaIndex (0,1,7),true,(78217/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 10, 491, 39, 11, 13],⟨areaIndex (3,4,7),false,(409081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[0, 484, 486, 489, 46, 47, 507],⟨areaIndex (1,2,8),true,(25317/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 485, 487, 490, 46, 22, 33],⟨areaIndex (1,8,9),true,(179293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 486, 488, 491, 498, 52, 10],⟨areaIndex (2,8,9),true,(172339/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 489],⟨areaIndex (0,1,3),true,(35597/50000)⟩⟩, .regular ⟨.polynomial 28,[13, 490],⟨areaIndex (0,2,3),true,(729171/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 491],⟨areaIndex (2,3,5),true,(729171/1000000)⟩⟩, .regular ⟨.polynomial 0,[487, 7, 39],⟨areaIndex (0,3,7),false,(519039/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(519039/1000000)⟩, ⟨areaIndex (2,3,5),true,(729171/1000000)⟩, ⟨areaIndex (0,2,3),true,(729171/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(35597/50000)⟩, ⟨areaIndex (2,8,9),true,(172339/1000000)⟩, ⟨areaIndex (1,8,9),true,(179293/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(25317/250000)⟩, ⟨areaIndex (3,4,7),false,(409081/1000000)⟩, ⟨areaIndex (0,1,7),true,(78217/500000)⟩,
   ⟨areaIndex (1,7,8),true,(11209/100000)⟩, ⟨areaIndex (2,3,8),true,(172907/1000000)⟩, ⟨areaIndex (1,3,8),true,(82117/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 0,[488, 8, 30],⟨areaIndex (1,3,7),false,(76637/200000)⟩⟩, .regular ⟨.polynomial 31,[12, 47, 497],⟨areaIndex (1,3,4),true,(178917/500000)⟩⟩,
   .regular ⟨.polynomial 32,[48, 7, 491],⟨areaIndex (1,4,9),true,(372893/1000000)⟩⟩, .regular ⟨.polynomial 33,[13, 504, 499],⟨areaIndex (2,3,4),true,(358907/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[51, 503, 22],⟨areaIndex (2,4,5),true,(228757/500000)⟩⟩, .regular ⟨.polynomial 35,[506, 9, 494],⟨areaIndex (2,4,9),true,(358339/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[505, 21, 43],⟨areaIndex (2,5,9),true,(383203/1000000)⟩⟩, .regular ⟨.polynomial 55,[20, 500, 49],⟨areaIndex (3,5,7),true,(70027/200000)⟩⟩,
   .regular ⟨.polynomial 62,[61, 516, 522, 6, 7],⟨areaIndex (1,2,4),true,(113563/1000000)⟩⟩, .regular ⟨.polynomial 4,[543, 512, 11, 521, 493],⟨areaIndex (1,2,3),true,(4407/40000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 513, 532, 0, 496],⟨areaIndex (1,3,9),true,(107809/1000000)⟩⟩, .regular ⟨.polynomial 38,[14, 504, 534, 51, 11],⟨areaIndex (1,3,8),true,(32859/200000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(32859/200000)⟩, ⟨areaIndex (1,3,9),true,(107809/1000000)⟩, ⟨areaIndex (1,2,3),true,(4407/40000)⟩,
   ⟨areaIndex (1,2,4),true,(113563/1000000)⟩, ⟨areaIndex (3,5,7),true,(70027/200000)⟩, ⟨areaIndex (2,5,9),true,(383203/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(358339/1000000)⟩, ⟨areaIndex (2,4,5),true,(228757/500000)⟩, ⟨areaIndex (2,3,4),true,(358907/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(372893/1000000)⟩, ⟨areaIndex (1,3,4),true,(178917/500000)⟩, ⟨areaIndex (1,3,7),false,(76637/200000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 51,[60, 22, 535, 13, 498],⟨areaIndex (3,5,8),true,(24571/250000)⟩⟩, .regular ⟨.polynomial 7,[15, 506, 536, 27, 13],⟨areaIndex (2,3,8),true,(173049/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[542, 512, 535, 15, 34],⟨areaIndex (0,3,5),true,(149/1250)⟩⟩, .regular ⟨.polynomial 10,[6, 45, 523, 17, 529, 38, 503],⟨areaIndex (2,4,7),true,(67749/500000)⟩⟩,
   .regular ⟨.polynomial 63,[7, 539, 517, 19, 22, 39, 502],⟨areaIndex (1,4,8),true,(6303/62500)⟩⟩, .regular ⟨.polynomial 40,[13, 536, 515, 55, 12, 47, 471],⟨areaIndex (0,4,7),true,(43813/200000)⟩⟩,
   .regular ⟨.polynomial 13,[48, 519, 511, 51, 541, 2, 37],⟨areaIndex (0,7,8),true,(158009/1000000)⟩⟩, .regular ⟨.polynomial 14,[11, 520, 512, 14, 6, 3, 38],⟨areaIndex (5,7,8),true,(10129/62500)⟩⟩,
   .regular ⟨.polynomial 57,[513, 14, 512, 4, 32, 521, 39],⟨areaIndex (7,8,9),true,(333/3125)⟩⟩, .regular ⟨.polynomial 17,[19, 520, 518, 43, 529, 22, 41],⟨areaIndex (1,3,7),true,(8219/40000)⟩⟩,
   .regular ⟨.polynomial 42,[530, 15, 46, 44, 19, 521, 42],⟨areaIndex (1,7,9),true,(39897/250000)⟩⟩, .regular ⟨.polynomial 43,[26, 522, 8, 537, 555, 37, 506],⟨areaIndex (0,2,7),true,(20167/200000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(20167/200000)⟩, ⟨areaIndex (1,7,9),true,(39897/250000)⟩, ⟨areaIndex (1,3,7),true,(8219/40000)⟩,
   ⟨areaIndex (7,8,9),true,(333/3125)⟩, ⟨areaIndex (5,7,8),true,(10129/62500)⟩, ⟨areaIndex (0,7,8),true,(158009/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(43813/200000)⟩, ⟨areaIndex (1,4,8),true,(6303/62500)⟩, ⟨areaIndex (2,4,7),true,(67749/500000)⟩,
   ⟨areaIndex (0,3,5),true,(149/1250)⟩, ⟨areaIndex (2,3,8),true,(173049/1000000)⟩, ⟨areaIndex (3,5,8),true,(24571/250000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 52,[25, 541, 9, 39, 552, 36, 510],⟨areaIndex (5,7,9),true,(56283/500000)⟩⟩, .regular ⟨.polynomial 45,[513, 33, 3],⟨areaIndex (0,3,7),false,(51857/100000)⟩⟩,
   .regular ⟨.polynomial 58,[514, 549, 14],⟨areaIndex (0,1,8),false,(38949/62500)⟩⟩, .regular ⟨.polynomial 53,[3, 9, 11],⟨areaIndex (0,2,4),true,(227699/500000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 9, 44],⟨areaIndex (0,2,8),true,(77633/200000)⟩⟩, .regular ⟨.polynomial 48,[5, 546, 44],⟨areaIndex (0,2,9),true,(185833/500000)⟩⟩,
   .regular ⟨.polynomial 21,[553, 11, 523],⟨areaIndex (0,3,7),true,(344009/1000000)⟩⟩, .regular ⟨.polynomial 54,[14, 36, 520],⟨areaIndex (1,4,9),true,(373141/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[18, 533, 528],⟨areaIndex (2,3,4),true,(359049/1000000)⟩⟩, .regular ⟨.polynomial 49,[17, 532, 51],⟨areaIndex (2,4,5),true,(458563/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[21, 527, 14],⟨areaIndex (3,5,7),true,(88337/250000)⟩⟩, .regular ⟨.polynomial 60,[526, 524, 14],⟨areaIndex (4,7,9),true,(3657/12500)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(3657/12500)⟩, ⟨areaIndex (3,5,7),true,(88337/250000)⟩, ⟨areaIndex (2,4,5),true,(458563/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(359049/1000000)⟩, ⟨areaIndex (1,4,9),true,(373141/1000000)⟩, ⟨areaIndex (0,3,7),true,(344009/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(185833/500000)⟩, ⟨areaIndex (0,2,8),true,(77633/200000)⟩, ⟨areaIndex (0,2,4),true,(227699/500000)⟩,
   ⟨areaIndex (0,1,8),false,(38949/62500)⟩, ⟨areaIndex (0,3,7),false,(51857/100000)⟩, ⟨areaIndex (5,7,9),true,(56283/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.support 61 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [533, 10] ⟨areaIndex (0,3,4),true,(137571/1000000)⟩, .regular ⟨.polynomial 24,[27],⟨areaIndex (1,2,5),true,(4407/40000)⟩⟩,
   .regular ⟨.polynomial 25,[39],⟨areaIndex (3,4,5),false,(270829/1000000)⟩⟩, .regular ⟨.polynomial 26,[6],⟨areaIndex (2,4,5),false,(640951/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[6],⟨areaIndex (2,3,4),false,(541437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[528, 549, 23, 49, 12, 47, 542],⟨areaIndex (2,7,8),true,(129947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[529, 550, 24, 50, 12, 554, 36],⟨areaIndex (2,7,9),true,(89067/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[16, 52, 24, 51, 45, 33, 29],⟨areaIndex (2,3,7),true,(118647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[530, 0, 13, 20, 565, 10, 542],⟨areaIndex (4,5,7),true,(58211/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[531, 31, 568, 16, 30, 46],⟨areaIndex (3,5,8),true,(98347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[20, 539, 27, 569, 49, 24],⟨areaIndex (1,3,8),true,(10283/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[21, 540, 28, 570, 49, 3],⟨areaIndex (2,3,8),true,(6933/40000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(6933/40000)⟩, ⟨areaIndex (1,3,8),true,(10283/62500)⟩, ⟨areaIndex (3,5,8),true,(98347/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(58211/250000)⟩, ⟨areaIndex (2,3,7),true,(118647/500000)⟩, ⟨areaIndex (2,7,9),true,(89067/500000)⟩,
   ⟨areaIndex (2,7,8),true,(129947/1000000)⟩, ⟨areaIndex (2,3,4),false,(541437/1000000)⟩, ⟨areaIndex (2,4,5),false,(640951/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(270829/1000000)⟩, ⟨areaIndex (1,2,5),true,(4407/40000)⟩, ⟨areaIndex (0,3,4),true,(137571/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 544, 549, 0, 562, 26, 556],⟨areaIndex (1,7,8),true,(112319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[503, 14, 548, 5, 583, 52, 581],⟨areaIndex (0,1,7),true,(156463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 5, 549, 34, 9, 11],⟨areaIndex (3,4,7),false,(40567/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[0, 542, 544, 547, 41, 42, 565],⟨areaIndex (1,2,8),true,(101651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 543, 545, 548, 41, 20, 29],⟨areaIndex (1,8,9),true,(90253/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 544, 546, 549, 556, 47, 10],⟨areaIndex (2,8,9),true,(86673/500000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 547],⟨areaIndex (0,1,3),true,(712169/1000000)⟩⟩, .regular ⟨.polynomial 28,[13, 548],⟨areaIndex (0,2,3),true,(729797/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 549],⟨areaIndex (2,3,5),true,(729797/1000000)⟩⟩, .regular ⟨.polynomial 0,[545, 7, 35],⟨areaIndex (0,3,7),false,(518541/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[546, 8, 27],⟨areaIndex (1,3,7),false,(380007/1000000)⟩⟩, .regular ⟨.polynomial 31,[12, 42, 555],⟨areaIndex (1,3,4),true,(44797/125000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(44797/125000)⟩, ⟨areaIndex (1,3,7),false,(380007/1000000)⟩, ⟨areaIndex (0,3,7),false,(518541/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(729797/1000000)⟩, ⟨areaIndex (0,2,3),true,(729797/1000000)⟩, ⟨areaIndex (0,1,3),true,(712169/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(86673/500000)⟩, ⟨areaIndex (1,8,9),true,(90253/500000)⟩, ⟨areaIndex (1,2,8),true,(101651/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(40567/100000)⟩, ⟨areaIndex (0,1,7),true,(156463/1000000)⟩, ⟨areaIndex (1,7,8),true,(112319/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 32,[43, 7, 549],⟨areaIndex (1,4,9),true,(187177/500000)⟩⟩, .regular ⟨.polynomial 34,[45, 560, 16],⟨areaIndex (2,4,5),true,(230671/500000)⟩⟩,
   .regular ⟨.polynomial 35,[563, 8, 551],⟨areaIndex (2,4,9),true,(179673/500000)⟩⟩, .regular ⟨.polynomial 36,[562, 20, 38],⟨areaIndex (2,5,9),true,(3837/10000)⟩⟩,
   .regular ⟨.polynomial 55,[18, 557, 44],⟨areaIndex (3,5,7),true,(353411/1000000)⟩⟩, .regular ⟨.polynomial 62,[55, 573, 579, 5, 6],⟨areaIndex (1,2,4),true,(114669/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[600, 569, 10, 578, 550],⟨areaIndex (1,2,3),true,(110259/1000000)⟩⟩, .regular ⟨.polynomial 6,[12, 570, 589, 0, 553],⟨areaIndex (1,3,9),true,(107859/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 561, 591, 46, 10],⟨areaIndex (1,3,8),true,(82289/500000)⟩⟩, .regular ⟨.polynomial 51,[54, 21, 592, 12, 555],⟨areaIndex (3,5,8),true,(6153/62500)⟩⟩,
   .regular ⟨.polynomial 7,[14, 563, 593, 26, 12],⟨areaIndex (2,3,8),true,(173447/1000000)⟩⟩, .regular ⟨.polynomial 39,[599, 569, 592, 14, 31],⟨areaIndex (0,3,5),true,(23877/200000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(23877/200000)⟩, ⟨areaIndex (2,3,8),true,(173447/1000000)⟩, ⟨areaIndex (3,5,8),true,(6153/62500)⟩,
   ⟨areaIndex (1,3,8),true,(82289/500000)⟩, ⟨areaIndex (1,3,9),true,(107859/1000000)⟩, ⟨areaIndex (1,2,3),true,(110259/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(114669/1000000)⟩, ⟨areaIndex (3,5,7),true,(353411/1000000)⟩, ⟨areaIndex (2,5,9),true,(3837/10000)⟩,
   ⟨areaIndex (2,4,9),true,(179673/500000)⟩, ⟨areaIndex (2,4,5),true,(230671/500000)⟩, ⟨areaIndex (1,4,9),true,(187177/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 10,[6, 41, 580, 16, 586, 35, 560],⟨areaIndex (2,4,7),true,(136417/1000000)⟩⟩, .regular ⟨.polynomial 63,[7, 596, 574, 18, 21, 36, 559],⟨areaIndex (1,4,8),true,(5053/50000)⟩⟩,
   .regular ⟨.polynomial 56,[36, 43, 573, 19, 588, 2, 560],⟨areaIndex (1,5,7),true,(8009/62500)⟩⟩, .regular ⟨.polynomial 13,[44, 576, 568, 47, 598, 2, 34],⟨areaIndex (0,7,8),true,(160741/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 577, 569, 14, 6, 3, 35],⟨areaIndex (5,7,8),true,(659/4000)⟩⟩, .regular ⟨.polynomial 17,[17, 576, 574, 39, 585, 20, 37],⟨areaIndex (1,3,7),true,(25731/125000)⟩⟩,
   .regular ⟨.polynomial 42,[586, 14, 42, 40, 17, 577, 38],⟨areaIndex (1,7,9),true,(4007/25000)⟩⟩, .regular ⟨.polynomial 43,[24, 578, 7, 593, 611, 35, 562],⟨areaIndex (0,2,7),true,(100937/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[568, 603, 11],⟨areaIndex (0,1,8),false,(622901/1000000)⟩⟩, .regular ⟨.polynomial 46,[31, 5, 32],⟨areaIndex (0,1,8),true,(429523/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[605, 6, 575],⟨areaIndex (0,3,7),true,(346741/1000000)⟩⟩, .regular ⟨.polynomial 59,[591, 8, 38],⟨areaIndex (1,4,5),true,(113497/250000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(113497/250000)⟩, ⟨areaIndex (0,3,7),true,(346741/1000000)⟩, ⟨areaIndex (0,1,8),true,(429523/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(622901/1000000)⟩, ⟨areaIndex (0,2,7),true,(100937/1000000)⟩, ⟨areaIndex (1,7,9),true,(4007/25000)⟩,
   ⟨areaIndex (1,3,7),true,(25731/125000)⟩, ⟨areaIndex (5,7,8),true,(659/4000)⟩, ⟨areaIndex (0,7,8),true,(160741/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(8009/62500)⟩, ⟨areaIndex (1,4,8),true,(5053/50000)⟩, ⟨areaIndex (2,4,7),true,(136417/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 54,[10, 31, 573],⟨areaIndex (1,4,9),true,(187283/500000)⟩⟩, .regular ⟨.polynomial 22,[14, 586, 581],⟨areaIndex (2,3,4),true,(359447/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[13, 585, 41],⟨areaIndex (2,4,5),true,(462261/1000000)⟩⟩, .regular ⟨.polynomial 23,[17, 580, 10],⟨areaIndex (3,5,7),true,(178099/500000)⟩⟩,
   .regular ⟨.polynomial 25,[31],⟨areaIndex (3,4,5),false,(270203/1000000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (2,4,5),false,(640553/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3],⟨areaIndex (2,3,4),false,(537739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[10, 42, 15, 41, 35, 24, 20],⟨areaIndex (2,3,7),true,(237843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[578, 0, 9, 12, 613, 5, 590],⟨areaIndex (4,5,7),true,(11769/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[547, 5, 592, 1, 627, 38, 625],⟨areaIndex (0,1,7),true,(156487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[4, 1, 593, 21, 3, 5],⟨areaIndex (3,4,7),false,(40269/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[0, 586, 588, 591, 27, 10, 16],⟨areaIndex (1,8,9),true,(4539/25000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(4539/25000)⟩, ⟨areaIndex (3,4,7),false,(40269/100000)⟩, ⟨areaIndex (0,1,7),true,(156487/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(11769/50000)⟩, ⟨areaIndex (2,3,7),true,(237843/1000000)⟩, ⟨areaIndex (2,3,4),false,(537739/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(640553/1000000)⟩, ⟨areaIndex (3,4,5),false,(270203/1000000)⟩, ⟨areaIndex (3,5,7),true,(178099/500000)⟩,
   ⟨areaIndex (2,4,5),true,(462261/1000000)⟩, ⟨areaIndex (2,3,4),true,(359447/1000000)⟩, ⟨areaIndex (1,4,9),true,(187283/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(712169/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(156487/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(429523/1000000)⟩, ⟨areaIndex (0,2,3),true,(729797/1000000)⟩, ⟨areaIndex (0,3,7),true,(346741/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(25731/125000)⟩,
   ⟨areaIndex (1,4,5),true,(113497/250000)⟩, ⟨areaIndex (1,8,9),true,(4539/25000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),false,(640553/1000000)⟩, ⟨areaIndex (2,4,9),true,(179673/500000)⟩]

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
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hsub : exported.all (state47.contains) = true := by decide +kernel
  intro e he
  exact hb48 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmmpmpmppStage1
