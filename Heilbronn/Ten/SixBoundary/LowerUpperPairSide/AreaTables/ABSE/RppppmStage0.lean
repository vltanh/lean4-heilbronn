module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rppppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(168467/200000)), ((105659/1000000),(589857/1000000)), ((93/250),(881867/1000000)), ((88717/200000),(907/1000)), ((105659/1000000),(881867/1000000)), ((88717/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(322787/500000)), ((119811/1000000),(9507/12500)), ((90037/500000),(907/1000)), ((4883/40000),(781161/1000000)), ((557493/1000000),(1)), ((119813/1000000),(595043/1000000))]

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
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) false, Bracket.fact (0,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (1,3,8) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(210484710581/250000000000)⟩, ⟨areaIndex (2,5,9),false,(212338999/250000000)⟩, ⟨areaIndex (2,4,5),false,(881867/1000000)⟩,
   ⟨areaIndex (2,3,9),false,(123588359/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (0,3,9),false,(787187/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881867/1000000)⟩, ⟨areaIndex (0,2,3),false,(179872185911/200000000000)⟩,
   ⟨areaIndex (0,1,9),false,(204051593643/250000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118133/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(20127814089/200000000000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (210484710581/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (212338999/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881867/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123588359/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787187/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881867/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179872185911/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (204051593643/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118133/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (20127814089/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,4,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 1 2 3 5 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 9 2 3 5 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 4 0 3 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 4 3 5 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 5 0 3 7 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 9 0 1 3 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 7 0 2 4 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 8 0 2 3 4

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,1,3,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,2,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,2,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,2,7,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,3,8,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,4,8,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,3,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def terms23 : SignedPoly := [((1),[(3,7,9),(1,3,7)]), ((-1023/1000),[(3,7,9)]), ((-1023/1000),[(1,3,9)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(4,7,8)]), ((-1),[(5,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,1,3) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,2,4) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,2,8) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,3,9) 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (3,7,9) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨0,1,3,7,9⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨7,0,1,3,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 5 0 3 7 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 2 5 0 4 7 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 7 9 0 1 3 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,3,7) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,5,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 2 5 1 3 7 9

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,1,7,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (0,2,9) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 0 9 1 3 7 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (1,3,7,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 0 9 2 3 7 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 7 8 0 1 3 5

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def terms48 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation49 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 4 8 0 2 3 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 5 7 0 1 2 3

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (2,3,4,9)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,1,7,8)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (1,5,7,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (2,5,7,9)

def clause55 : Clause := [(relation55.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   clause48_holds S hs,
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 50, 45],⟨areaIndex (2,3,7),false,(713361/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 51, 43],⟨areaIndex (2,4,7),false,(695867/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[55, 40, 52, 46, 8],⟨areaIndex (0,3,7),true,(130387/1000000)⟩⟩, .regular ⟨.polynomial 3,[59, 30, 56, 38, 9],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 4,[57, 28, 53, 34, 11],⟨areaIndex (2,3,8),true,(55281/500000)⟩⟩, .regular ⟨.polynomial 5,[57, 28, 56, 30, 7],⟨areaIndex (0,2,7),true,(10261/100000)⟩⟩,
   .regular ⟨.polynomial 6,[52, 39, 3, 40, 16],⟨areaIndex (3,5,7),true,(132241/1000000)⟩⟩, .regular ⟨.polynomial 7,[0, 63, 30, 62, 35, 61, 11],⟨areaIndex (0,1,7),true,(10647/100000)⟩⟩,
   .regular ⟨.polynomial 8,[37, 46, 31, 52, 36, 48, 14],⟨areaIndex (3,5,7),true,(6711/40000)⟩⟩, .regular ⟨.polynomial 9,[6, 33, 25, 61, 48, 39, 7],⟨areaIndex (0,3,8),true,(31491/250000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 34, 22, 40, 26, 36, 8],⟨areaIndex (3,5,8),true,(130961/1000000)⟩⟩, .regular ⟨.polynomial 11,[26, 62, 49, 40, 55, 34, 12],⟨areaIndex (0,3,7),true,(137087/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(137087/1000000)⟩, ⟨areaIndex (3,5,8),true,(130961/1000000)⟩, ⟨areaIndex (0,3,8),true,(31491/250000)⟩,
   ⟨areaIndex (3,5,7),true,(6711/40000)⟩, ⟨areaIndex (0,1,7),true,(10647/100000)⟩, ⟨areaIndex (3,5,7),true,(132241/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(10261/100000)⟩, ⟨areaIndex (2,3,8),true,(55281/500000)⟩, ⟨areaIndex (1,2,3),true,(52731/500000)⟩,
   ⟨areaIndex (0,3,7),true,(130387/1000000)⟩, ⟨areaIndex (2,4,7),false,(695867/1000000)⟩, ⟨areaIndex (2,3,7),false,(713361/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[45, 60, 0, 47, 4, 39, 22],⟨areaIndex (2,7,9),true,(114133/1000000)⟩⟩, .regular ⟨.polynomial 13,[65, 29, 37, 1, 62, 32, 12],⟨areaIndex (0,4,8),true,(1809/12500)⟩⟩,
   .regular ⟨.polynomial 14,[44, 53, 61, 35, 66, 30, 22],⟨areaIndex (4,7,8),true,(47193/500000)⟩⟩, .regular ⟨.polynomial 15,[25, 7, 3],⟨areaIndex (1,3,7),false,(318461/500000)⟩⟩,
   .regular ⟨.polynomial 16,[23, 2, 40],⟨areaIndex (0,2,8),false,(644147/1000000)⟩⟩, .regular ⟨.polynomial 17,[11, 56, 38],⟨areaIndex (0,2,8),true,(28861/100000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 56, 5],⟨areaIndex (0,2,9),true,(309743/1000000)⟩⟩, .regular ⟨.polynomial 19,[9, 56, 33],⟨areaIndex (0,3,9),true,(77991/250000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 57, 33],⟨areaIndex (0,4,9),true,(2067/6250)⟩⟩, .regular ⟨.polynomial 21,[16, 42, 37],⟨areaIndex (2,3,7),true,(148281/500000)⟩⟩,
   .regular ⟨.polynomial 22,[46, 43, 7],⟨areaIndex (2,4,7),true,(140193/500000)⟩⟩, .support 23 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [38, 7] ⟨areaIndex (1,3,9),true,(52647/500000)⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(52647/500000)⟩, ⟨areaIndex (2,4,7),true,(140193/500000)⟩, ⟨areaIndex (2,3,7),true,(148281/500000)⟩,
   ⟨areaIndex (0,4,9),true,(2067/6250)⟩, ⟨areaIndex (0,3,9),true,(77991/250000)⟩, ⟨areaIndex (0,2,9),true,(309743/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(28861/100000)⟩, ⟨areaIndex (0,2,8),false,(644147/1000000)⟩, ⟨areaIndex (1,3,7),false,(318461/500000)⟩,
   ⟨areaIndex (4,7,8),true,(47193/500000)⟩, ⟨areaIndex (0,4,8),true,(1809/12500)⟩, ⟨areaIndex (2,7,9),true,(114133/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[20],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 25,[45],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[36, 59, 14, 18, 7, 61, 53],⟨areaIndex (2,7,9),true,(2021/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[35, 22, 17, 9, 70, 53, 47],⟨areaIndex (4,5,8),true,(7087/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, false⟩,[35, 52, 14, 10, 81, 58],⟨areaIndex (2,3,8),true,(111849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[12, 50, 68, 23, 75, 58, 18],⟨areaIndex (3,5,7),true,(185817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[13, 51, 69, 24, 73, 56, 2],⟨areaIndex (4,5,7),true,(193179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,0,3, true⟩,[37, 4, 69, 25, 84, 11],⟨areaIndex (0,3,7),true,(34781/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,0,4, true⟩,[38, 5, 70, 26, 84, 11],⟨areaIndex (0,4,7),true,(141897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,3, true⟩,[39, 6, 71, 27, 43, 29, 9],⟨areaIndex (1,3,7),false,(37663/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[0, 50, 65, 66, 89, 2],⟨areaIndex (0,3,8),true,(5143/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[9, 5, 58, 13, 91, 90, 89],⟨areaIndex (0,1,7),true,(2416/15625)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(2416/15625)⟩, ⟨areaIndex (0,3,8),true,(5143/40000)⟩, ⟨areaIndex (1,3,7),false,(37663/62500)⟩,
   ⟨areaIndex (0,4,7),true,(141897/1000000)⟩, ⟨areaIndex (0,3,7),true,(34781/250000)⟩, ⟨areaIndex (4,5,7),true,(193179/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(185817/1000000)⟩, ⟨areaIndex (2,3,8),true,(111849/1000000)⟩, ⟨areaIndex (4,5,8),true,(7087/40000)⟩,
   ⟨areaIndex (2,7,9),true,(2021/12500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(52731/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[10, 6, 59, 14, 10],⟨areaIndex (2,3,7),false,(628183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[0, 53, 58, 8, 89, 84, 4],⟨areaIndex (0,4,8),true,(195829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[1, 54, 59, 9, 64, 58, 7],⟨areaIndex (4,5,8),true,(49953/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[41, 8, 62, 16, 91, 90],⟨areaIndex (0,2,7),true,(25689/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[42, 9, 63, 17, 42],⟨areaIndex (2,4,7),false,(74461/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[43, 2, 63, 65, 43],⟨areaIndex (2,5,8),false,(117811/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[1, 27, 63, 66, 69, 59, 57],⟨areaIndex (3,8,9),true,(61019/500000)⟩⟩, .regular ⟨.polynomial 26,[82, 28],⟨areaIndex (0,2,4),true,(173559/250000)⟩⟩,
   .regular ⟨.polynomial 27,[29, 56],⟨areaIndex (2,4,5),true,(173559/250000)⟩⟩, .regular ⟨.polynomial 28,[55, 9, 78],⟨areaIndex (0,3,7),false,(89371/200000)⟩⟩,
   .regular ⟨.polynomial 29,[53, 8, 70],⟨areaIndex (0,2,8),false,(296519/500000)⟩⟩, .regular ⟨.polynomial 30,[7, 86, 68],⟨areaIndex (0,2,8),true,(72189/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(72189/250000)⟩, ⟨areaIndex (0,2,8),false,(296519/500000)⟩, ⟨areaIndex (0,3,7),false,(89371/200000)⟩,
   ⟨areaIndex (2,4,5),true,(173559/250000)⟩, ⟨areaIndex (0,2,4),true,(173559/250000)⟩, ⟨areaIndex (3,8,9),true,(61019/500000)⟩,
   ⟨areaIndex (2,5,8),false,(117811/200000)⟩, ⟨areaIndex (2,4,7),false,(74461/125000)⟩, ⟨areaIndex (0,2,7),true,(25689/250000)⟩,
   ⟨areaIndex (4,5,8),true,(49953/250000)⟩, ⟨areaIndex (0,4,8),true,(195829/1000000)⟩, ⟨areaIndex (2,3,7),false,(628183/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[13, 85, 5],⟨areaIndex (0,3,9),true,(343613/1000000)⟩⟩, .regular ⟨.polynomial 32,[65, 6, 60],⟨areaIndex (3,7,9),true,(154019/500000)⟩⟩,
   .regular ⟨.polynomial 33,[105, 88, 14, 1, 59],⟨areaIndex (0,3,7),true,(14417/100000)⟩⟩, .regular ⟨.polynomial 4,[104, 75, 3, 81, 58],⟨areaIndex (2,3,8),true,(111869/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 75, 103, 29, 54],⟨areaIndex (0,2,7),true,(102781/1000000)⟩⟩, .regular ⟨.polynomial 34,[17, 3, 91, 86, 7],⟨areaIndex (1,7,9),true,(32931/200000)⟩⟩,
   .regular ⟨.polynomial 9,[3, 78, 70, 10, 93, 84, 13],⟨areaIndex (0,3,8),true,(18667/125000)⟩⟩, .regular ⟨.polynomial 10,[25, 79, 67, 85, 71, 10, 14],⟨areaIndex (3,5,8),true,(77919/500000)⟩⟩,
   .regular ⟨.polynomial 35,[72, 107, 95, 85, 1, 79, 14],⟨areaIndex (0,3,7),true,(36957/250000)⟩⟩, .regular ⟨.polynomial 36,[42, 108, 96, 12, 19, 80, 15],⟨areaIndex (0,4,7),true,(6217/40000)⟩⟩,
   .regular ⟨.polynomial 14,[88, 97, 105, 79, 14, 74, 66],⟨areaIndex (4,7,8),true,(94411/1000000)⟩⟩, .regular ⟨.polynomial 37,[93, 97, 105, 5, 113, 9, 69],⟨areaIndex (5,7,9),true,(123231/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(123231/1000000)⟩, ⟨areaIndex (4,7,8),true,(94411/1000000)⟩, ⟨areaIndex (0,4,7),true,(6217/40000)⟩,
   ⟨areaIndex (0,3,7),true,(36957/250000)⟩, ⟨areaIndex (3,5,8),true,(77919/500000)⟩, ⟨areaIndex (0,3,8),true,(18667/125000)⟩,
   ⟨areaIndex (1,7,9),true,(32931/200000)⟩, ⟨areaIndex (0,2,7),true,(102781/1000000)⟩, ⟨areaIndex (2,3,8),true,(111869/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(14417/100000)⟩, ⟨areaIndex (3,7,9),true,(154019/500000)⟩, ⟨areaIndex (0,3,9),true,(343613/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 15,[70, 24, 3],⟨areaIndex (1,3,7),false,(578027/1000000)⟩⟩, .regular ⟨.polynomial 17,[8, 100, 82],⟨areaIndex (0,2,8),true,(288781/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 100, 35],⟨areaIndex (0,2,9),true,(357461/1000000)⟩⟩, .regular ⟨.polynomial 21,[11, 84, 79],⟨areaIndex (2,3,7),true,(297869/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[88, 85, 5],⟨areaIndex (2,4,7),true,(280411/1000000)⟩⟩, .support 23 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [15, 4] ⟨areaIndex (1,3,9),true,(66993/500000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[76, 99, 9, 30, 3, 101, 93],⟨areaIndex (2,7,9),true,(221/1250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, false⟩,[74, 91, 29, 5, 120, 97],⟨areaIndex (2,3,8),true,(1748/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[75, 92, 30, 6, 119, 70],⟨areaIndex (2,5,8),false,(583231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[22, 90, 108, 16, 115, 98, 13],⟨areaIndex (3,5,7),true,(198139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[23, 91, 109, 17, 113, 25, 31],⟨areaIndex (4,5,7),true,(205797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[45, 1, 94, 7, 45],⟨areaIndex (2,3,7),false,(615861/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(615861/1000000)⟩, ⟨areaIndex (4,5,7),true,(205797/1000000)⟩, ⟨areaIndex (3,5,7),true,(198139/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(583231/1000000)⟩, ⟨areaIndex (2,3,8),true,(1748/15625)⟩, ⟨areaIndex (2,7,9),true,(221/1250)⟩,
   ⟨areaIndex (1,3,9),true,(66993/500000)⟩, ⟨areaIndex (2,4,7),true,(280411/1000000)⟩, ⟨areaIndex (2,3,7),true,(297869/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(357461/1000000)⟩, ⟨areaIndex (0,2,8),true,(288781/1000000)⟩, ⟨areaIndex (1,3,7),false,(578027/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[0, 88, 93, 4, 28, 119, 14],⟨areaIndex (0,4,8),true,(50057/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[1, 89, 94, 5, 28, 93, 2],⟨areaIndex (4,5,8),true,(204281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[76, 3, 97, 9, 76],⟨areaIndex (2,4,7),false,(58307/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[0, 16, 96, 99, 102, 92, 25],⟨areaIndex (3,8,9),true,(63649/500000)⟩⟩,
   .regular ⟨.polynomial 26,[115, 17],⟨areaIndex (0,2,4),true,(694261/1000000)⟩⟩, .regular ⟨.polynomial 27,[18, 89],⟨areaIndex (2,4,5),true,(694261/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[85, 5, 102],⟨areaIndex (0,2,8),false,(588639/1000000)⟩⟩, .regular ⟨.polynomial 31,[24, 116, 3],⟨areaIndex (0,3,9),true,(184817/500000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 101, 96],⟨areaIndex (2,3,7),true,(18617/62500)⟩⟩, .regular ⟨.polynomial 39,[104, 14, 21],⟨areaIndex (2,5,9),true,(393031/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[98, 6, 93],⟨areaIndex (3,7,9),true,(156649/500000)⟩⟩, .regular ⟨.polynomial 33,[138, 121, 47, 3, 92],⟨areaIndex (0,3,7),true,(149099/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(149099/1000000)⟩, ⟨areaIndex (3,7,9),true,(156649/500000)⟩, ⟨areaIndex (2,5,9),true,(393031/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(18617/62500)⟩, ⟨areaIndex (0,3,9),true,(184817/500000)⟩, ⟨areaIndex (0,2,8),false,(588639/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(694261/1000000)⟩, ⟨areaIndex (0,2,4),true,(694261/1000000)⟩, ⟨areaIndex (3,8,9),true,(63649/500000)⟩,
   ⟨areaIndex (2,4,7),false,(58307/100000)⟩, ⟨areaIndex (4,5,8),true,(204281/1000000)⟩, ⟨areaIndex (0,4,8),true,(50057/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 5,[7, 107, 135, 19, 86],⟨areaIndex (0,2,7),true,(102787/1000000)⟩⟩, .regular ⟨.polynomial 9,[1, 109, 101, 8, 124, 115, 10],⟨areaIndex (0,3,8),true,(76679/500000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 110, 98, 116, 102, 8, 11],⟨areaIndex (3,5,8),true,(8059/50000)⟩⟩, .regular ⟨.polynomial 11,[4, 138, 125, 116, 7, 110, 88],⟨areaIndex (0,3,7),true,(75383/500000)⟩⟩,
   .regular ⟨.polynomial 36,[29, 139, 127, 10, 15, 111, 19],⟨areaIndex (0,4,7),true,(78843/500000)⟩⟩, .regular ⟨.polynomial 40,[122, 7, 6, 64, 23, 112, 63],⟨areaIndex (1,7,9),true,(85533/500000)⟩⟩,
   .regular ⟨.polynomial 14,[120, 129, 137, 111, 13, 106, 98],⟨areaIndex (4,7,8),true,(94413/1000000)⟩⟩, .regular ⟨.polynomial 37,[125, 129, 137, 1, 145, 8, 101],⟨areaIndex (5,7,9),true,(7779/62500)⟩⟩,
   .regular ⟨.polynomial 15,[102, 56, 4],⟨areaIndex (1,3,7),false,(575089/1000000)⟩⟩, .regular ⟨.polynomial 41,[57, 131, 3],⟨areaIndex (0,1,9),true,(41869/100000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 133, 115],⟨areaIndex (0,2,8),true,(288787/1000000)⟩⟩, .regular ⟨.polynomial 18,[10, 133, 28],⟨areaIndex (0,2,9),true,(372587/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(372587/1000000)⟩, ⟨areaIndex (0,2,8),true,(288787/1000000)⟩, ⟨areaIndex (0,1,9),true,(41869/100000)⟩,
   ⟨areaIndex (1,3,7),false,(575089/1000000)⟩, ⟨areaIndex (5,7,9),true,(7779/62500)⟩, ⟨areaIndex (4,7,8),true,(94413/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(85533/500000)⟩, ⟨areaIndex (0,4,7),true,(78843/500000)⟩, ⟨areaIndex (0,3,7),true,(75383/500000)⟩,
   ⟨areaIndex (3,5,8),true,(8059/50000)⟩, ⟨areaIndex (0,3,8),true,(76679/500000)⟩, ⟨areaIndex (0,2,7),true,(102787/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 22,[120, 117, 5],⟨areaIndex (2,4,7),true,(280413/1000000)⟩⟩, .support 23 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [14, 4] ⟨areaIndex (1,3,9),true,(68587/500000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[108, 131, 10, 62, 2, 133, 125],⟨areaIndex (2,7,9),true,(181593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, false⟩,[106, 123, 26, 4, 152, 129],⟨areaIndex (2,3,8),true,(111873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[107, 124, 27, 5, 151, 102],⟨areaIndex (2,5,8),false,(36177/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[22, 122, 140, 16, 147, 130, 14],⟨areaIndex (3,5,7),true,(99929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[23, 123, 141, 17, 145, 24, 28],⟨areaIndex (4,5,7),true,(8297/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[77, 1, 126, 22, 77],⟨areaIndex (2,3,7),false,(307071/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[0, 120, 125, 4, 27, 151, 15],⟨areaIndex (0,4,8),true,(200923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[1, 121, 126, 5, 27, 125, 2],⟨areaIndex (4,5,8),true,(204893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[108, 3, 129, 9, 108],⟨areaIndex (2,4,7),false,(290721/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[0, 16, 128, 131, 134, 124, 24],⟨areaIndex (3,8,9),true,(32059/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(32059/250000)⟩, ⟨areaIndex (2,4,7),false,(290721/500000)⟩, ⟨areaIndex (4,5,8),true,(204893/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(200923/1000000)⟩, ⟨areaIndex (2,3,7),false,(307071/500000)⟩, ⟨areaIndex (4,5,7),true,(8297/40000)⟩,
   ⟨areaIndex (3,5,7),true,(99929/500000)⟩, ⟨areaIndex (2,5,8),false,(36177/62500)⟩, ⟨areaIndex (2,3,8),true,(111873/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(181593/1000000)⟩, ⟨areaIndex (1,3,9),true,(68587/500000)⟩, ⟨areaIndex (2,4,7),true,(280413/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 26,[147, 17],⟨areaIndex (0,2,4),true,(694263/1000000)⟩⟩, .regular ⟨.polynomial 27,[18, 121],⟨areaIndex (2,4,5),true,(694263/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[117, 5, 134],⟨areaIndex (0,2,8),false,(73493/125000)⟩⟩, .regular ⟨.polynomial 42,[26, 149, 12],⟨areaIndex (0,2,9),true,(18869/50000)⟩⟩,
   .regular ⟨.polynomial 31,[26, 149, 4],⟨areaIndex (0,3,9),true,(187297/500000)⟩⟩, .regular ⟨.polynomial 38,[13, 134, 129],⟨areaIndex (2,3,7),true,(297873/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[137, 15, 22],⟨areaIndex (2,5,9),true,(399057/1000000)⟩⟩, .regular ⟨.polynomial 32,[131, 7, 126],⟨areaIndex (3,7,9),true,(78559/250000)⟩⟩,
   .regular ⟨.polynomial 43,[149, 153, 132, 22, 148, 154, 121],⟨areaIndex (1,7,8),true,(93413/1000000)⟩⟩, .regular ⟨.polynomial 9,[29, 141, 133, 8, 156, 147, 10],⟨areaIndex (0,3,8),true,(30811/200000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 142, 130, 148, 134, 8, 11],⟨areaIndex (3,5,8),true,(161907/1000000)⟩⟩, .regular ⟨.polynomial 11,[3, 170, 157, 148, 6, 142, 120],⟨areaIndex (0,3,7),true,(37853/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(37853/250000)⟩, ⟨areaIndex (3,5,8),true,(161907/1000000)⟩, ⟨areaIndex (0,3,8),true,(30811/200000)⟩,
   ⟨areaIndex (1,7,8),true,(93413/1000000)⟩, ⟨areaIndex (3,7,9),true,(78559/250000)⟩, ⟨areaIndex (2,5,9),true,(399057/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(297873/1000000)⟩, ⟨areaIndex (0,3,9),true,(187297/500000)⟩, ⟨areaIndex (0,2,9),true,(18869/50000)⟩,
   ⟨areaIndex (0,2,8),false,(73493/125000)⟩, ⟨areaIndex (2,4,5),true,(694263/1000000)⟩, ⟨areaIndex (0,2,4),true,(694263/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 36,[29, 171, 159, 10, 15, 143, 19],⟨areaIndex (0,4,7),true,(158997/1000000)⟩⟩, .regular ⟨.polynomial 40,[154, 6, 5, 96, 23, 144, 95],⟨areaIndex (1,7,9),true,(43339/250000)⟩⟩,
   .regular ⟨.polynomial 37,[156, 160, 168, 0, 176, 6, 132],⟨areaIndex (5,7,9),true,(31201/250000)⟩⟩, .regular ⟨.polynomial 15,[133, 87, 3],⟨areaIndex (1,3,7),false,(574443/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[88, 162, 2],⟨areaIndex (0,1,9),true,(21049/50000)⟩⟩, .regular ⟨.polynomial 44,[157, 8, 141],⟨areaIndex (1,3,7),true,(279413/1000000)⟩⟩,
   .support 23 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [10, 2] ⟨areaIndex (1,3,9),true,(137783/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[137, 1, 7, 91, 15, 162, 154],⟨areaIndex (2,7,9),true,(36649/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[135, 152, 23, 33, 179, 130],⟨areaIndex (2,5,8),false,(578137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[18, 150, 168, 44, 175, 158, 10],⟨areaIndex (3,5,7),true,(200111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[19, 151, 169, 45, 173, 20, 24],⟨areaIndex (4,5,7),true,(51917/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[105, 1, 154, 17, 105],⟨areaIndex (2,3,7),false,(613889/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(613889/1000000)⟩, ⟨areaIndex (4,5,7),true,(51917/250000)⟩, ⟨areaIndex (3,5,7),true,(200111/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(578137/1000000)⟩, ⟨areaIndex (2,7,9),true,(36649/200000)⟩, ⟨areaIndex (1,3,9),true,(137783/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(279413/1000000)⟩, ⟨areaIndex (0,1,9),true,(21049/50000)⟩, ⟨areaIndex (1,3,7),false,(574443/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(31201/250000)⟩, ⟨areaIndex (1,7,9),true,(43339/250000)⟩, ⟨areaIndex (0,4,7),true,(158997/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[0, 148, 153, 32, 23, 179, 11],⟨areaIndex (0,4,8),true,(201203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[1, 149, 154, 33, 23, 153, 2],⟨areaIndex (4,5,8),true,(204983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[136, 3, 157, 37, 136],⟨areaIndex (2,4,7),false,(581199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[0, 44, 156, 159, 162, 152, 19],⟨areaIndex (3,8,9),true,(321/2500)⟩⟩,
   .regular ⟨.polynomial 29,[143, 3, 160],⟨areaIndex (0,2,8),false,(36729/62500)⟩⟩, .regular ⟨.polynomial 42,[52, 175, 9],⟨areaIndex (0,2,9),true,(47379/125000)⟩⟩,
   .regular ⟨.polynomial 31,[20, 175, 2],⟨areaIndex (0,3,9),true,(75091/200000)⟩⟩, .regular ⟨.polynomial 39,[162, 11, 16],⟨areaIndex (2,5,9),true,(401049/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[156, 4, 151],⟨areaIndex (3,7,9),true,(393/1250)⟩⟩, .regular ⟨.polynomial 43,[15, 178, 157, 16, 173, 179, 146],⟨areaIndex (1,7,8),true,(93733/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[28, 179, 158, 4, 42, 180, 147],⟨areaIndex (2,7,8),true,(93187/1000000)⟩⟩, .regular ⟨.polynomial 9,[23, 167, 159, 34, 182, 173, 8],⟨areaIndex (0,3,8),true,(77111/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(77111/500000)⟩, ⟨areaIndex (2,7,8),true,(93187/1000000)⟩, ⟨areaIndex (1,7,8),true,(93733/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(393/1250)⟩, ⟨areaIndex (2,5,9),true,(401049/1000000)⟩, ⟨areaIndex (0,3,9),true,(75091/200000)⟩,
   ⟨areaIndex (0,2,9),true,(47379/125000)⟩, ⟨areaIndex (0,2,8),false,(36729/62500)⟩, ⟨areaIndex (3,8,9),true,(321/2500)⟩,
   ⟨areaIndex (2,4,7),false,(581199/1000000)⟩, ⟨areaIndex (4,5,8),true,(204983/1000000)⟩, ⟨areaIndex (0,4,8),true,(201203/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 10,[14, 168, 156, 174, 160, 34, 9],⟨areaIndex (3,5,8),true,(32403/200000)⟩⟩, .regular ⟨.polynomial 11,[4, 196, 183, 174, 6, 168, 146],⟨areaIndex (0,3,7),true,(37881/250000)⟩⟩,
   .regular ⟨.polynomial 36,[55, 197, 185, 36, 13, 169, 17],⟨areaIndex (0,4,7),true,(159233/1000000)⟩⟩, .regular ⟨.polynomial 40,[21, 7, 6, 122, 20, 170, 121],⟨areaIndex (1,7,9),true,(174233/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[182, 187, 194, 6, 202, 164, 158],⟨areaIndex (5,7,8),true,(46513/500000)⟩⟩, .regular ⟨.polynomial 14,[179, 188, 196, 6, 40, 165, 157],⟨areaIndex (4,7,8),true,(47217/500000)⟩⟩,
   .regular ⟨.polynomial 37,[184, 188, 196, 2, 204, 9, 160],⟨areaIndex (5,7,9),true,(62457/500000)⟩⟩, .regular ⟨.polynomial 15,[161, 115, 5],⟨areaIndex (1,3,7),false,(574331/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[116, 190, 4],⟨areaIndex (0,1,9),true,(421857/1000000)⟩⟩, .regular ⟨.polynomial 17,[68, 192, 10],⟨areaIndex (0,2,8),true,(144487/500000)⟩⟩,
   .regular ⟨.polynomial 44,[186, 12, 170],⟨areaIndex (1,3,7),true,(279733/1000000)⟩⟩, .regular ⟨.polynomial 21,[55, 12, 171],⟨areaIndex (2,3,7),true,(14903/50000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(14903/50000)⟩, ⟨areaIndex (1,3,7),true,(279733/1000000)⟩, ⟨areaIndex (0,2,8),true,(144487/500000)⟩,
   ⟨areaIndex (0,1,9),true,(421857/1000000)⟩, ⟨areaIndex (1,3,7),false,(574331/1000000)⟩, ⟨areaIndex (5,7,9),true,(62457/500000)⟩,
   ⟨areaIndex (4,7,8),true,(47217/500000)⟩, ⟨areaIndex (5,7,8),true,(46513/500000)⟩, ⟨areaIndex (1,7,9),true,(174233/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(159233/1000000)⟩, ⟨areaIndex (0,3,7),true,(37881/250000)⟩, ⟨areaIndex (3,5,8),true,(32403/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 22,[180, 13, 6],⟨areaIndex (2,4,7),true,(280621/1000000)⟩⟩, .support 23 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [16, 5] ⟨areaIndex (1,3,9),true,(13789/100000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[168, 3, 12, 122, 20, 193, 185],⟨areaIndex (2,7,9),true,(91937/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, false⟩,[166, 183, 26, 5, 212, 189],⟨areaIndex (2,3,8),true,(55949/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[167, 184, 27, 6, 211, 162],⟨areaIndex (2,5,8),false,(577857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[24, 18, 200, 76, 207, 190, 16],⟨areaIndex (3,5,7),true,(200181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[25, 19, 201, 77, 205, 52, 28],⟨areaIndex (4,5,7),true,(103869/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[137, 1, 186, 7, 137],⟨areaIndex (2,3,7),false,(613819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[0, 180, 21, 4, 55, 211, 17],⟨areaIndex (0,4,8),true,(10063/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[1, 181, 22, 5, 55, 185, 2],⟨areaIndex (4,5,8),true,(102507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[168, 3, 189, 9, 57, 217],⟨areaIndex (0,2,7),true,(102809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[169, 4, 190, 10, 169],⟨areaIndex (2,4,7),false,(581129/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(581129/1000000)⟩, ⟨areaIndex (0,2,7),true,(102809/1000000)⟩, ⟨areaIndex (4,5,8),true,(102507/500000)⟩,
   ⟨areaIndex (0,4,8),true,(10063/50000)⟩, ⟨areaIndex (2,3,7),false,(613819/1000000)⟩, ⟨areaIndex (4,5,7),true,(103869/500000)⟩,
   ⟨areaIndex (3,5,7),true,(200181/1000000)⟩, ⟨areaIndex (2,5,8),false,(577857/1000000)⟩, ⟨areaIndex (2,3,8),true,(55949/500000)⟩,
   ⟨areaIndex (2,7,9),true,(91937/500000)⟩, ⟨areaIndex (1,3,9),true,(13789/100000)⟩, ⟨areaIndex (2,4,7),true,(280621/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[0, 18, 25, 192, 195, 185, 27],⟨areaIndex (3,8,9),true,(128431/1000000)⟩⟩, .regular ⟨.polynomial 26,[208, 19],⟨areaIndex (0,2,4),true,(173571/250000)⟩⟩,
   .regular ⟨.polynomial 27,[20, 21],⟨areaIndex (2,4,5),true,(69431/100000)⟩⟩, .regular ⟨.polynomial 29,[178, 6, 195],⟨areaIndex (0,2,8),false,(587607/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 211, 29],⟨areaIndex (0,2,8),true,(72249/250000)⟩⟩, .regular ⟨.polynomial 42,[6, 211, 14],⟨areaIndex (0,2,9),true,(379683/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[30, 211, 5],⟨areaIndex (0,3,9),true,(375653/1000000)⟩⟩, .regular ⟨.polynomial 38,[15, 32, 191],⟨areaIndex (2,3,7),true,(59617/200000)⟩⟩,
   .regular ⟨.polynomial 39,[199, 17, 25],⟨areaIndex (2,5,9),true,(100447/250000)⟩⟩, .regular ⟨.polynomial 32,[193, 8, 188],⟨areaIndex (3,7,9),true,(314431/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[231, 202, 5, 208, 185],⟨areaIndex (2,3,8),true,(111901/1000000)⟩⟩, .regular ⟨.polynomial 5,[9, 202, 230, 22, 181],⟨areaIndex (0,2,7),true,(102811/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(102811/1000000)⟩, ⟨areaIndex (2,3,8),true,(111901/1000000)⟩, ⟨areaIndex (3,7,9),true,(314431/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(100447/250000)⟩, ⟨areaIndex (2,3,7),true,(59617/200000)⟩, ⟨areaIndex (0,3,9),true,(375653/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(379683/1000000)⟩, ⟨areaIndex (0,2,8),true,(72249/250000)⟩, ⟨areaIndex (0,2,8),false,(587607/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(69431/100000)⟩, ⟨areaIndex (0,2,4),true,(173571/250000)⟩, ⟨areaIndex (3,8,9),true,(128431/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 43,[25, 217, 196, 27, 212, 218, 185],⟨areaIndex (1,7,8),true,(46937/500000)⟩⟩, .regular ⟨.polynomial 45,[5, 218, 197, 7, 2, 219, 186],⟨areaIndex (2,7,8),true,(93293/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[36, 206, 198, 12, 221, 212, 14],⟨areaIndex (0,3,8),true,(77131/500000)⟩⟩, .regular ⟨.polynomial 10,[21, 207, 34, 213, 199, 12, 15],⟨areaIndex (3,5,8),true,(81029/500000)⟩⟩,
   .regular ⟨.polynomial 11,[6, 235, 222, 213, 9, 207, 185],⟨areaIndex (0,3,7),true,(151549/1000000)⟩⟩, .regular ⟨.polynomial 36,[35, 236, 224, 14, 20, 208, 24],⟨areaIndex (0,4,7),true,(15933/100000)⟩⟩,
   .regular ⟨.polynomial 40,[31, 9, 8, 161, 28, 209, 160],⟨areaIndex (1,7,9),true,(174617/1000000)⟩⟩, .regular ⟨.polynomial 46,[221, 226, 233, 6, 241, 203, 197],⟨areaIndex (5,7,8),true,(93041/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[218, 227, 235, 6, 18, 204, 196],⟨areaIndex (4,7,8),true,(5903/62500)⟩⟩, .regular ⟨.polynomial 37,[223, 227, 235, 2, 243, 11, 199],⟨areaIndex (5,7,9),true,(62479/500000)⟩⟩,
   .regular ⟨.polynomial 15,[200, 154, 5],⟨areaIndex (1,3,7),false,(287153/500000)⟩⟩, .regular ⟨.polynomial 41,[155, 229, 4],⟨areaIndex (0,1,9),true,(422241/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(422241/1000000)⟩, ⟨areaIndex (1,3,7),false,(287153/500000)⟩, ⟨areaIndex (5,7,9),true,(62479/500000)⟩,
   ⟨areaIndex (4,7,8),true,(5903/62500)⟩, ⟨areaIndex (5,7,8),true,(93041/1000000)⟩, ⟨areaIndex (1,7,9),true,(174617/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(15933/100000)⟩, ⟨areaIndex (0,3,7),true,(151549/1000000)⟩, ⟨areaIndex (3,5,8),true,(81029/500000)⟩,
   ⟨areaIndex (0,3,8),true,(77131/500000)⟩, ⟨areaIndex (2,7,8),true,(93293/1000000)⟩, ⟨areaIndex (1,7,8),true,(46937/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 17,[12, 231, 10],⟨areaIndex (0,2,8),true,(18069/62500)⟩⟩, .regular ⟨.polynomial 18,[13, 231, 34],⟨areaIndex (0,2,9),true,(75937/200000)⟩⟩,
   .regular ⟨.polynomial 44,[226, 13, 210],⟨areaIndex (1,3,7),true,(139937/500000)⟩⟩, .regular ⟨.polynomial 21,[16, 13, 211],⟨areaIndex (2,3,7),true,(149097/500000)⟩⟩,
   .regular ⟨.polynomial 22,[220, 14, 7],⟨areaIndex (2,4,7),true,(280741/1000000)⟩⟩, .support 23 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [19, 6] ⟨areaIndex (1,3,9),true,(137911/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[208, 3, 13, 162, 4, 233, 225],⟨areaIndex (2,7,9),true,(184127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, false⟩,[206, 223, 34, 6, 252, 229],⟨areaIndex (2,3,8),true,(22383/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[207, 224, 35, 7, 251, 202],⟨areaIndex (2,5,8),false,(2889/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[29, 19, 240, 21, 247, 230, 17],⟨areaIndex (3,5,7),true,(100101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[30, 20, 241, 22, 245, 31, 36],⟨areaIndex (4,5,7),true,(207767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[177, 1, 226, 7, 177],⟨areaIndex (2,3,7),false,(306899/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(306899/500000)⟩, ⟨areaIndex (4,5,7),true,(207767/1000000)⟩, ⟨areaIndex (3,5,7),true,(100101/500000)⟩,
   ⟨areaIndex (2,5,8),false,(2889/5000)⟩, ⟨areaIndex (2,3,8),true,(22383/200000)⟩, ⟨areaIndex (2,7,9),true,(184127/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(137911/1000000)⟩, ⟨areaIndex (2,4,7),true,(280741/1000000)⟩, ⟨areaIndex (2,3,7),true,(149097/500000)⟩,
   ⟨areaIndex (1,3,7),true,(139937/500000)⟩, ⟨areaIndex (0,2,9),true,(75937/200000)⟩, ⟨areaIndex (0,2,8),true,(18069/62500)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[0, 220, 22, 4, 34, 251, 18],⟨areaIndex (0,4,8),true,(100643/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[1, 221, 23, 5, 34, 225, 2],⟨areaIndex (4,5,8),true,(205033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[208, 3, 229, 9, 36, 257],⟨areaIndex (0,2,7),true,(12853/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[209, 4, 230, 10, 209],⟨areaIndex (2,4,7),false,(5811/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[0, 19, 26, 232, 235, 225, 30],⟨areaIndex (3,8,9),true,(64219/500000)⟩⟩, .regular ⟨.polynomial 26,[248, 20],⟨areaIndex (0,2,4),true,(347149/500000)⟩⟩,
   .regular ⟨.polynomial 27,[21, 22],⟨areaIndex (2,4,5),true,(694339/1000000)⟩⟩, .regular ⟨.polynomial 29,[218, 6, 235],⟨areaIndex (0,2,8),false,(587581/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 251, 30],⟨areaIndex (0,2,8),true,(289117/1000000)⟩⟩, .regular ⟨.polynomial 42,[6, 251, 14],⟨areaIndex (0,2,9),true,(379951/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[31, 251, 5],⟨areaIndex (0,3,9),true,(3757/10000)⟩⟩, .regular ⟨.polynomial 38,[15, 33, 231],⟨areaIndex (2,3,7),true,(9319/31250)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(9319/31250)⟩, ⟨areaIndex (0,3,9),true,(3757/10000)⟩, ⟨areaIndex (0,2,9),true,(379951/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(289117/1000000)⟩, ⟨areaIndex (0,2,8),false,(587581/1000000)⟩, ⟨areaIndex (2,4,5),true,(694339/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(347149/500000)⟩, ⟨areaIndex (3,8,9),true,(64219/500000)⟩, ⟨areaIndex (2,4,7),false,(5811/10000)⟩,
   ⟨areaIndex (0,2,7),true,(12853/125000)⟩, ⟨areaIndex (4,5,8),true,(205033/1000000)⟩, ⟨areaIndex (0,4,8),true,(100643/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 39,[239, 17, 26],⟨areaIndex (2,5,9),true,(80417/200000)⟩⟩, .regular ⟨.polynomial 32,[233, 8, 228],⟨areaIndex (3,7,9),true,(157219/500000)⟩⟩,
   .regular ⟨.polynomial 4,[271, 242, 5, 248, 225],⟨areaIndex (2,3,8),true,(111917/1000000)⟩⟩, .regular ⟨.polynomial 5,[9, 242, 270, 22, 221],⟨areaIndex (0,2,7),true,(4113/40000)⟩⟩,
   .regular ⟨.polynomial 47,[250, 3, 247, 9, 194],⟨areaIndex (2,4,9),true,(30891/250000)⟩⟩, .regular ⟨.polynomial 43,[26, 258, 237, 29, 253, 259, 226],⟨areaIndex (1,7,8),true,(5871/62500)⟩⟩,
   .regular ⟨.polynomial 45,[6, 259, 238, 8, 3, 260, 227],⟨areaIndex (2,7,8),true,(93341/1000000)⟩⟩, .regular ⟨.polynomial 9,[38, 247, 239, 13, 262, 253, 15],⟨areaIndex (0,3,8),true,(38569/250000)⟩⟩,
   .regular ⟨.polynomial 10,[22, 248, 36, 254, 240, 13, 16],⟨areaIndex (3,5,8),true,(162077/1000000)⟩⟩, .regular ⟨.polynomial 11,[7, 276, 263, 254, 10, 248, 226],⟨areaIndex (0,3,7),true,(30311/200000)⟩⟩,
   .regular ⟨.polynomial 36,[37, 277, 265, 15, 21, 249, 25],⟨areaIndex (0,4,7),true,(159357/1000000)⟩⟩, .regular ⟨.polynomial 40,[32, 10, 9, 202, 29, 250, 201],⟨areaIndex (1,7,9),true,(87387/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(87387/500000)⟩, ⟨areaIndex (0,4,7),true,(159357/1000000)⟩, ⟨areaIndex (0,3,7),true,(30311/200000)⟩,
   ⟨areaIndex (3,5,8),true,(162077/1000000)⟩, ⟨areaIndex (0,3,8),true,(38569/250000)⟩, ⟨areaIndex (2,7,8),true,(93341/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(5871/62500)⟩, ⟨areaIndex (2,4,9),true,(30891/250000)⟩, ⟨areaIndex (0,2,7),true,(4113/40000)⟩,
   ⟨areaIndex (2,3,8),true,(111917/1000000)⟩, ⟨areaIndex (3,7,9),true,(157219/500000)⟩, ⟨areaIndex (2,5,9),true,(80417/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 46,[262, 267, 274, 6, 282, 244, 238],⟨areaIndex (5,7,8),true,(11631/125000)⟩⟩, .regular ⟨.polynomial 14,[259, 268, 276, 6, 19, 245, 237],⟨areaIndex (4,7,8),true,(18891/200000)⟩⟩,
   .regular ⟨.polynomial 37,[264, 268, 276, 2, 284, 12, 240],⟨areaIndex (5,7,9),true,(7811/62500)⟩⟩, .regular ⟨.polynomial 15,[241, 195, 5],⟨areaIndex (1,3,7),false,(5743/10000)⟩⟩,
   .regular ⟨.polynomial 41,[196, 270, 4],⟨areaIndex (0,1,9),true,(211199/500000)⟩⟩, .regular ⟨.polynomial 17,[13, 272, 10],⟨areaIndex (0,2,8),true,(144583/500000)⟩⟩,
   .regular ⟨.polynomial 18,[14, 272, 35],⟨areaIndex (0,2,9),true,(23747/62500)⟩⟩, .regular ⟨.polynomial 44,[267, 13, 251],⟨areaIndex (1,3,7),true,(4374/15625)⟩⟩,
   .regular ⟨.polynomial 21,[17, 13, 252],⟨areaIndex (2,3,7),true,(149129/500000)⟩⟩, .regular ⟨.polynomial 22,[261, 14, 7],⟨areaIndex (2,4,7),true,(70199/250000)⟩⟩,
   .support 23 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [20, 6] ⟨areaIndex (1,3,9),true,(34479/250000)⟩, .regular ⟨.polynomial 48,[28],⟨areaIndex (2,3,4),false,(305661/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(305661/1000000)⟩, ⟨areaIndex (1,3,9),true,(34479/250000)⟩, ⟨areaIndex (2,4,7),true,(70199/250000)⟩,
   ⟨areaIndex (2,3,7),true,(149129/500000)⟩, ⟨areaIndex (1,3,7),true,(4374/15625)⟩, ⟨areaIndex (0,2,9),true,(23747/62500)⟩,
   ⟨areaIndex (0,2,8),true,(144583/500000)⟩, ⟨areaIndex (0,1,9),true,(211199/500000)⟩, ⟨areaIndex (1,3,7),false,(5743/10000)⟩,
   ⟨areaIndex (5,7,9),true,(7811/62500)⟩, ⟨areaIndex (4,7,8),true,(18891/200000)⟩, ⟨areaIndex (5,7,8),true,(11631/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[250, 4, 14, 204, 5, 275, 267],⟨areaIndex (2,7,9),true,(23029/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, false⟩,[248, 265, 36, 7, 294, 271],⟨areaIndex (2,3,8),true,(111923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[249, 266, 37, 8, 293, 244],⟨areaIndex (2,5,8),false,(288887/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[31, 20, 282, 23, 289, 272, 18],⟨areaIndex (3,5,7),true,(50053/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[32, 21, 283, 24, 287, 33, 38],⟨areaIndex (4,5,7),true,(207783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[219, 1, 268, 8, 219],⟨areaIndex (2,3,7),false,(153447/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[0, 262, 23, 4, 36, 293, 19],⟨areaIndex (0,4,8),true,(12581/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[1, 263, 24, 5, 36, 267, 2],⟨areaIndex (4,5,8),true,(51261/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[250, 3, 271, 10, 38, 299],⟨areaIndex (0,2,7),true,(102831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[251, 4, 272, 11, 251],⟨areaIndex (2,4,7),false,(145271/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[0, 20, 27, 274, 277, 267, 32],⟨areaIndex (3,8,9),true,(3211/25000)⟩⟩, .regular ⟨.polynomial 26,[290, 21],⟨areaIndex (0,2,4),true,(138861/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(138861/200000)⟩, ⟨areaIndex (3,8,9),true,(3211/25000)⟩, ⟨areaIndex (2,4,7),false,(145271/250000)⟩,
   ⟨areaIndex (0,2,7),true,(102831/1000000)⟩, ⟨areaIndex (4,5,8),true,(51261/250000)⟩, ⟨areaIndex (0,4,8),true,(12581/62500)⟩,
   ⟨areaIndex (2,3,7),false,(153447/250000)⟩, ⟨areaIndex (4,5,7),true,(207783/1000000)⟩, ⟨areaIndex (3,5,7),true,(50053/250000)⟩,
   ⟨areaIndex (2,5,8),false,(288887/500000)⟩, ⟨areaIndex (2,3,8),true,(111923/1000000)⟩, ⟨areaIndex (2,7,9),true,(23029/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 27,[22, 23],⟨areaIndex (2,4,5),true,(694353/1000000)⟩⟩, .regular ⟨.polynomial 29,[260, 6, 277],⟨areaIndex (0,2,8),false,(587571/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 293, 31],⟨areaIndex (0,2,8),true,(72293/250000)⟩⟩, .regular ⟨.polynomial 42,[6, 293, 14],⟨areaIndex (0,2,9),true,(380063/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[32, 293, 5],⟨areaIndex (0,3,9),true,(93929/250000)⟩⟩, .regular ⟨.polynomial 38,[15, 34, 273],⟨areaIndex (2,3,7),true,(37283/125000)⟩⟩,
   .regular ⟨.polynomial 39,[281, 17, 27],⟨areaIndex (2,5,9),true,(12569/31250)⟩⟩, .regular ⟨.polynomial 32,[275, 8, 270],⟨areaIndex (3,7,9),true,(7861/25000)⟩⟩,
   .regular ⟨.polynomial 49,[316, 39, 8, 295, 266],⟨areaIndex (1,2,4),true,(109599/1000000)⟩⟩, .regular ⟨.polynomial 4,[314, 285, 6, 291, 268],⟨areaIndex (2,3,8),true,(27981/250000)⟩⟩,
   .regular ⟨.polynomial 5,[10, 285, 313, 24, 264],⟨areaIndex (0,2,7),true,(6427/62500)⟩⟩, .regular ⟨.polynomial 43,[27, 300, 279, 30, 295, 301, 268],⟨areaIndex (1,7,8),true,(46981/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(46981/500000)⟩, ⟨areaIndex (0,2,7),true,(6427/62500)⟩, ⟨areaIndex (2,3,8),true,(27981/250000)⟩,
   ⟨areaIndex (1,2,4),true,(109599/1000000)⟩, ⟨areaIndex (3,7,9),true,(7861/25000)⟩, ⟨areaIndex (2,5,9),true,(12569/31250)⟩,
   ⟨areaIndex (2,3,7),true,(37283/125000)⟩, ⟨areaIndex (0,3,9),true,(93929/250000)⟩, ⟨areaIndex (0,2,9),true,(380063/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(72293/250000)⟩, ⟨areaIndex (0,2,8),false,(587571/1000000)⟩, ⟨areaIndex (2,4,5),true,(694353/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 45,[6, 301, 280, 8, 2, 302, 269],⟨areaIndex (2,7,8),true,(93361/1000000)⟩⟩, .regular ⟨.polynomial 9,[39, 289, 281, 13, 304, 295, 15],⟨areaIndex (0,3,8),true,(77141/500000)⟩⟩,
   .regular ⟨.polynomial 10,[22, 290, 37, 296, 282, 13, 16],⟨areaIndex (3,5,8),true,(162087/1000000)⟩⟩, .regular ⟨.polynomial 11,[7, 318, 305, 296, 10, 290, 268],⟨areaIndex (0,3,7),true,(151557/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[38, 319, 307, 15, 21, 291, 25],⟨areaIndex (0,4,7),true,(159369/1000000)⟩⟩, .regular ⟨.polynomial 40,[33, 10, 9, 244, 30, 292, 243],⟨areaIndex (1,7,9),true,(4371/25000)⟩⟩,
   .regular ⟨.polynomial 50,[297, 23, 13, 294, 14, 288, 278],⟨areaIndex (4,8,9),true,(12371/125000)⟩⟩, .regular ⟨.polynomial 51,[327, 27, 267, 312, 326, 294, 279],⟨areaIndex (1,5,7),true,(103373/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[306, 311, 318, 8, 326, 288, 282],⟨areaIndex (5,7,8),true,(93051/1000000)⟩⟩, .regular ⟨.polynomial 14,[303, 312, 320, 8, 21, 289, 281],⟨areaIndex (4,7,8),true,(47229/500000)⟩⟩,
   .regular ⟨.polynomial 37,[308, 312, 320, 4, 328, 14, 284],⟨areaIndex (5,7,9),true,(124983/1000000)⟩⟩, .regular ⟨.polynomial 15,[285, 239, 7],⟨areaIndex (1,3,7),false,(287149/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(287149/500000)⟩, ⟨areaIndex (5,7,9),true,(124983/1000000)⟩, ⟨areaIndex (4,7,8),true,(47229/500000)⟩,
   ⟨areaIndex (5,7,8),true,(93051/1000000)⟩, ⟨areaIndex (1,5,7),true,(103373/1000000)⟩, ⟨areaIndex (4,8,9),true,(12371/125000)⟩,
   ⟨areaIndex (1,7,9),true,(4371/25000)⟩, ⟨areaIndex (0,4,7),true,(159369/1000000)⟩, ⟨areaIndex (0,3,7),true,(151557/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(162087/1000000)⟩, ⟨areaIndex (0,3,8),true,(77141/500000)⟩, ⟨areaIndex (2,7,8),true,(93361/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 41,[240, 314, 6],⟨areaIndex (0,1,9),true,(6601/15625)⟩⟩, .regular ⟨.polynomial 17,[14, 316, 12],⟨areaIndex (0,2,8),true,(289193/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[15, 316, 37],⟨areaIndex (0,2,9),true,(11877/31250)⟩⟩, .regular ⟨.polynomial 19,[13, 316, 28],⟨areaIndex (0,3,9),true,(187861/500000)⟩⟩,
   .regular ⟨.polynomial 44,[312, 16, 296],⟨areaIndex (1,3,7),true,(139981/500000)⟩⟩, .regular ⟨.polynomial 52,[41, 284, 298],⟨areaIndex (2,4,9),false,(141403/200000)⟩⟩,
   .regular ⟨.polynomial 21,[20, 17, 298],⟨areaIndex (2,3,7),true,(59657/200000)⟩⟩, .regular ⟨.polynomial 22,[307, 18, 9],⟨areaIndex (2,4,7),true,(280819/1000000)⟩⟩,
   .support 23 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [24, 8] ⟨areaIndex (1,3,9),true,(137917/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[295, 4, 17, 249, 6, 320, 312],⟨areaIndex (2,7,9),true,(46069/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, false⟩,[293, 310, 39, 8, 339, 316],⟨areaIndex (2,3,8),true,(111927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[33, 22, 326, 24, 333, 316, 20],⟨areaIndex (3,5,7),true,(25027/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(25027/125000)⟩, ⟨areaIndex (2,3,8),true,(111927/1000000)⟩, ⟨areaIndex (2,7,9),true,(46069/250000)⟩,
   ⟨areaIndex (1,3,9),true,(137917/1000000)⟩, ⟨areaIndex (2,4,7),true,(280819/1000000)⟩, ⟨areaIndex (2,3,7),true,(59657/200000)⟩,
   ⟨areaIndex (2,4,9),false,(141403/200000)⟩, ⟨areaIndex (1,3,7),true,(139981/500000)⟩, ⟨areaIndex (0,3,9),true,(187861/500000)⟩,
   ⟨areaIndex (0,2,9),true,(11877/31250)⟩, ⟨areaIndex (0,2,8),true,(289193/1000000)⟩, ⟨areaIndex (0,1,9),true,(6601/15625)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[34, 23, 327, 25, 331, 35, 40],⟨areaIndex (4,5,7),true,(20779/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[263, 1, 312, 6, 263],⟨areaIndex (2,3,7),false,(76723/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,9, false⟩,[264, 2, 313, 7, 8, 307, 290],⟨areaIndex (4,7,9),false,(716291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[1, 307, 26, 4, 39, 338, 22],⟨areaIndex (0,4,8),true,(2013/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[2, 308, 27, 5, 39, 312, 3],⟨areaIndex (4,5,8),true,(205049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[295, 4, 316, 9, 41, 344],⟨areaIndex (0,2,7),true,(51417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,2, false⟩,[3, 305, 23, 20, 33, 330, 329],⟨areaIndex (1,2,8),true,(19031/200000)⟩⟩, .regular ⟨.polynomial 26,[334, 21],⟨areaIndex (0,2,4),true,(173577/250000)⟩⟩,
   .regular ⟨.polynomial 27,[22, 23],⟨areaIndex (2,4,5),true,(694359/1000000)⟩⟩, .regular ⟨.polynomial 29,[304, 5, 321],⟨areaIndex (0,2,8),false,(587567/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[4, 336, 12],⟨areaIndex (0,2,9),true,(38011/100000)⟩⟩, .regular ⟨.polynomial 38,[12, 34, 315],⟨areaIndex (2,3,7),true,(18643/62500)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(18643/62500)⟩, ⟨areaIndex (0,2,9),true,(38011/100000)⟩, ⟨areaIndex (0,2,8),false,(587567/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(694359/1000000)⟩, ⟨areaIndex (0,2,4),true,(173577/250000)⟩, ⟨areaIndex (1,2,8),true,(19031/200000)⟩,
   ⟨areaIndex (0,2,7),true,(51417/500000)⟩, ⟨areaIndex (4,5,8),true,(205049/1000000)⟩, ⟨areaIndex (0,4,8),true,(2013/10000)⟩,
   ⟨areaIndex (4,7,9),false,(716291/1000000)⟩, ⟨areaIndex (2,3,7),false,(76723/125000)⟩, ⟨areaIndex (4,5,7),true,(20779/100000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 39,[323, 14, 25],⟨areaIndex (2,5,9),true,(402259/1000000)⟩⟩, .regular ⟨.polynomial 5,[5, 324, 352, 17, 303],⟨areaIndex (0,2,7),true,(20567/200000)⟩⟩,
   .regular ⟨.polynomial 43,[21, 339, 318, 25, 334, 340, 307],⟨areaIndex (1,7,8),true,(93973/1000000)⟩⟩, .regular ⟨.polynomial 45,[3, 340, 319, 4, 16, 341, 308],⟨areaIndex (2,7,8),true,(9337/100000)⟩⟩,
   .regular ⟨.polynomial 11,[44, 355, 342, 333, 24, 327, 305],⟨areaIndex (0,3,7),true,(75779/500000)⟩⟩, .regular ⟨.polynomial 40,[24, 4, 45, 280, 20, 328, 279],⟨areaIndex (1,7,9),true,(174867/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[340, 345, 352, 3, 360, 322, 316],⟨areaIndex (5,7,8),true,(23263/250000)⟩⟩, .regular ⟨.polynomial 14,[337, 346, 354, 3, 11, 323, 315],⟨areaIndex (4,7,8),true,(4723/50000)⟩⟩,
   .regular ⟨.polynomial 37,[342, 346, 354, 2, 362, 48, 318],⟨areaIndex (5,7,9),true,(62493/500000)⟩⟩, .regular ⟨.polynomial 15,[319, 273, 4],⟨areaIndex (1,3,7),false,(574297/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[274, 348, 4],⟨areaIndex (0,1,9),true,(422491/1000000)⟩⟩, .regular ⟨.polynomial 18,[9, 349, 25],⟨areaIndex (0,2,9),true,(380111/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(380111/1000000)⟩, ⟨areaIndex (0,1,9),true,(422491/1000000)⟩, ⟨areaIndex (1,3,7),false,(574297/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(62493/500000)⟩, ⟨areaIndex (4,7,8),true,(4723/50000)⟩, ⟨areaIndex (5,7,8),true,(23263/250000)⟩,
   ⟨areaIndex (1,7,9),true,(174867/1000000)⟩, ⟨areaIndex (0,3,7),true,(75779/500000)⟩, ⟨areaIndex (2,7,8),true,(9337/100000)⟩,
   ⟨areaIndex (1,7,8),true,(93973/1000000)⟩, ⟨areaIndex (0,2,7),true,(20567/200000)⟩, ⟨areaIndex (2,5,9),true,(402259/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 44,[344, 9, 328],⟨areaIndex (1,3,7),true,(279973/1000000)⟩⟩, .regular ⟨.polynomial 22,[337, 9, 5],⟨areaIndex (2,4,7),true,(28083/100000)⟩⟩,
   .support 23 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [54, 4] ⟨areaIndex (1,3,9),true,(68959/500000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[325, 2, 10, 279, 3, 350, 342],⟨areaIndex (2,7,9),true,(36859/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[18, 12, 355, 14, 359, 19, 23],⟨areaIndex (4,5,7),true,(207793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[319, 0, 340, 3, 21, 368],⟨areaIndex (0,2,7),true,(25709/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[320, 1, 341, 4, 320],⟨areaIndex (2,4,7),false,(290537/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[0, 11, 15, 343, 346, 336, 59],⟨areaIndex (3,8,9),true,(128441/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[359, 12],⟨areaIndex (0,2,4),true,(69431/100000)⟩⟩, .regular ⟨.polynomial 27,[13, 14],⟨areaIndex (2,4,5),true,(347181/500000)⟩⟩,
   .regular ⟨.polynomial 42,[4, 360, 6],⟨areaIndex (0,2,9),true,(380131/1000000)⟩⟩, .regular ⟨.polynomial 39,[346, 7, 14],⟨areaIndex (2,5,9),true,(402281/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(402281/1000000)⟩, ⟨areaIndex (0,2,9),true,(380131/1000000)⟩, ⟨areaIndex (2,4,5),true,(347181/500000)⟩,
   ⟨areaIndex (0,2,4),true,(69431/100000)⟩, ⟨areaIndex (3,8,9),true,(128441/1000000)⟩, ⟨areaIndex (2,4,7),false,(290537/500000)⟩,
   ⟨areaIndex (0,2,7),true,(25709/250000)⟩, ⟨areaIndex (4,5,7),true,(207793/1000000)⟩, ⟨areaIndex (2,7,9),true,(36859/200000)⟩,
   ⟨areaIndex (1,3,9),true,(68959/500000)⟩, ⟨areaIndex (2,4,7),true,(28083/100000)⟩, ⟨areaIndex (1,3,7),true,(279973/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 32,[340, 4, 335],⟨areaIndex (3,7,9),true,(314441/1000000)⟩⟩, .regular ⟨.polynomial 43,[12, 362, 341, 14, 357, 363, 330],⟨areaIndex (1,7,8),true,(93977/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[21, 350, 342, 5, 365, 356, 7],⟨areaIndex (0,3,8),true,(77143/500000)⟩⟩, .regular ⟨.polynomial 40,[14, 3, 2, 302, 12, 350, 301],⟨areaIndex (1,7,9),true,(174879/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[362, 366, 374, 0, 382, 3, 338],⟨areaIndex (5,7,9),true,(124987/1000000)⟩⟩, .regular ⟨.polynomial 53,[293, 368, 3],⟨areaIndex (0,1,8),true,(341601/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[294, 368, 2],⟨areaIndex (0,1,9),true,(422503/1000000)⟩⟩, .regular ⟨.polynomial 19,[4, 368, 11],⟨areaIndex (0,3,9),true,(375727/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[60, 6, 25],⟨areaIndex (1,5,8),true,(145201/500000)⟩⟩, .regular ⟨.polynomial 55,[356, 17, 4],⟨areaIndex (2,5,9),true,(201141/500000)⟩⟩,
   .regular ⟨.polynomial 48,[12],⟨areaIndex (2,3,4),false,(152819/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(152819/500000)⟩, ⟨areaIndex (2,5,9),true,(201141/500000)⟩, ⟨areaIndex (1,5,8),true,(145201/500000)⟩,
   ⟨areaIndex (0,3,9),true,(375727/1000000)⟩, ⟨areaIndex (0,1,9),true,(422503/1000000)⟩, ⟨areaIndex (0,1,8),true,(341601/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(124987/1000000)⟩, ⟨areaIndex (1,7,9),true,(174879/1000000)⟩, ⟨areaIndex (0,3,8),true,(77143/500000)⟩,
   ⟨areaIndex (1,7,8),true,(93977/1000000)⟩, ⟨areaIndex (3,7,9),true,(314441/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(341601/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(422503/1000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,2,4),true,(69431/100000)⟩,
   ⟨areaIndex (0,2,9),true,(380131/1000000)⟩, ⟨areaIndex (0,3,7),true,(75779/500000)⟩, ⟨areaIndex (0,3,8),true,(77143/500000)⟩,
   ⟨areaIndex (0,3,9),true,(375727/1000000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(19031/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(145201/500000)⟩, ⟨areaIndex (2,3,4),false,(152819/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347181/500000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(201141/500000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(314441/1000000)⟩]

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
  have hsub : exported.all (state27.contains) = true := by decide +kernel
  intro e he
  exact hb28 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppppmStage0
