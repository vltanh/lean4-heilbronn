module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmpmpppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpppmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(171493/250000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((433891/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((79249/250000),(907/1000)), ((29023/200000),(158689/200000)), ((21133/200000),(645551/1000000)), ((269243/1000000),(431073/500000)), ((71/100),(1)), ((119863/1000000),(147887/250000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(210737215539/250000000000)⟩, ⟨areaIndex (2,5,9),false,(53003491/62500000)⟩, ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩,
   ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,1,3),false,(204086728249/250000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (210737215539/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (53003491/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123580509/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (204086728249/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 1 2 3 5 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 9 1 3 5 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,1,3,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,3,4,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,3,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,7,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,5,8,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,5,8,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (3,5,7,9)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (4,5,7,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def terms18 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def relation26 : Relation := .fan (0,1,4) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,3,4) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,3,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,3,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (0,5,9) 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (1,3,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,4,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (2,5,7) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (2,5,9) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (3,5,9) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (4,5,9) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 4 7 1 2 3 5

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

def terms41 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   clause18_holds S hbox hs,
   clause19_holds S hbox hs,
   clause20_holds S hbox hs,
   clause21_holds S hbox hs,
   clause22_holds S hbox hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   clause40_holds S hs,
   clause41_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 50, 16],⟨areaIndex (0,7,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 50, 16],⟨areaIndex (0,8,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[54, 50, 53, 51, 11],⟨areaIndex (0,8,9),true,(106603/1000000)⟩⟩, .regular ⟨.polynomial 3,[57, 42, 56, 43, 13],⟨areaIndex (3,5,7),true,(55423/500000)⟩⟩,
   .regular ⟨.polynomial 4,[37, 16, 29, 25, 5],⟨areaIndex (3,5,8),true,(106701/1000000)⟩⟩, .regular ⟨.polynomial 5,[55, 18, 52, 21, 4],⟨areaIndex (4,5,7),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 6,[58, 21, 55, 24, 4],⟨areaIndex (3,4,8),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 7,[55, 20, 52, 23, 7],⟨areaIndex (0,7,9),true,(26837/250000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 66, 34, 65, 40, 63, 11],⟨areaIndex (0,1,7),true,(100267/1000000)⟩⟩, .regular ⟨.polynomial 9,[4, 50, 44, 40, 47, 33, 14],⟨areaIndex (2,8,9),true,(9737/100000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 63, 49],⟨areaIndex (0,1,3),true,(286267/1000000)⟩⟩, .regular ⟨.polynomial 11,[63, 60, 4],⟨areaIndex (0,3,4),true,(144063/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(144063/500000)⟩, ⟨areaIndex (0,1,3),true,(286267/1000000)⟩, ⟨areaIndex (2,8,9),true,(9737/100000)⟩,
   ⟨areaIndex (0,1,7),true,(100267/1000000)⟩, ⟨areaIndex (0,7,9),true,(26837/250000)⟩, ⟨areaIndex (3,4,8),true,(51063/500000)⟩,
   ⟨areaIndex (4,5,7),true,(51063/500000)⟩, ⟨areaIndex (3,5,8),true,(106701/1000000)⟩, ⟨areaIndex (3,5,7),true,(55423/500000)⟩,
   ⟨areaIndex (0,8,9),true,(106603/1000000)⟩, ⟨areaIndex (0,8,9),false,(508137/1000000)⟩, ⟨areaIndex (0,7,9),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[64, 58, 7],⟨areaIndex (0,3,5),true,(292701/1000000)⟩⟩, .regular ⟨.polynomial 13,[66, 5, 32],⟨areaIndex (0,3,9),true,(73337/250000)⟩⟩,
   .regular ⟨.polynomial 14,[60, 11, 26],⟨areaIndex (0,5,9),true,(292603/1000000)⟩⟩, .regular ⟨.polynomial 15,[40, 5, 27],⟨areaIndex (2,5,9),true,(28337/100000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 35, 29],⟨areaIndex (3,5,9),true,(148423/500000)⟩⟩, .regular ⟨.polynomial 17,[11, 33, 30],⟨areaIndex (4,5,9),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 18,[6],⟨areaIndex (0,1,3),false,(355937/500000)⟩⟩, .regular ⟨.polynomial 18,[8],⟨areaIndex (0,3,4),false,(713733/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[76],⟨areaIndex (1,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 20,[51],⟨areaIndex (2,4,9),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 20,[49],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (2,5,9),false,(355937/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(355937/500000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,4,9),false,(721/1000)⟩,
   ⟨areaIndex (1,3,4),false,(721/1000)⟩, ⟨areaIndex (0,3,4),false,(713733/1000000)⟩, ⟨areaIndex (0,1,3),false,(355937/500000)⟩,
   ⟨areaIndex (4,5,9),true,(144063/500000)⟩, ⟨areaIndex (3,5,9),true,(148423/500000)⟩, ⟨areaIndex (2,5,9),true,(28337/100000)⟩,
   ⟨areaIndex (0,5,9),true,(292603/1000000)⟩, ⟨areaIndex (0,3,9),true,(73337/250000)⟩, ⟨areaIndex (0,3,5),true,(292701/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 21,[8],⟨areaIndex (4,5,9),false,(71663/100000)⟩⟩, .regular ⟨.polynomial 22,[48],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[49],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 24,[57],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[9, 67, 81, 19, 15, 68],⟨areaIndex (3,5,7),true,(128903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[9, 22, 78, 81, 15, 77],⟨areaIndex (0,8,9),true,(32163/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[9, 52, 67, 69, 71, 61, 57],⟨areaIndex (2,7,9),true,(116991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[36, 26, 66, 69, 72, 62, 15],⟨areaIndex (2,8,9),true,(1833/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[36, 49, 67, 68, 75, 61, 58],⟨areaIndex (2,7,8),true,(112621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[5, 55, 62, 65, 75, 71, 69],⟨areaIndex (1,7,8),true,(116991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[7, 5, 60, 66, 92, 23, 89],⟨areaIndex (0,1,7),true,(3049/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[12, 52, 60, 63, 93, 91, 90],⟨areaIndex (0,1,8),true,(116991/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(116991/1000000)⟩, ⟨areaIndex (0,1,7),true,(3049/20000)⟩, ⟨areaIndex (1,7,8),true,(116991/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(112621/1000000)⟩, ⟨areaIndex (2,8,9),true,(1833/12500)⟩, ⟨areaIndex (2,7,9),true,(116991/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(32163/250000)⟩, ⟨areaIndex (3,5,7),true,(128903/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(71663/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[14, 52, 5, 65, 13, 12],⟨areaIndex (2,5,7),false,(626823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[0, 51, 4, 62, 71, 60, 59],⟨areaIndex (3,4,8),true,(30149/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[14, 50, 6, 63, 71, 21],⟨areaIndex (3,5,8),true,(25889/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,9, false⟩,[15, 51, 7, 64, 41, 13],⟨areaIndex (3,8,9),false,(646051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[0, 51, 59, 60, 63, 57, 22],⟨areaIndex (4,5,7),true,(1892/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,9, false⟩,[16, 54, 57, 0, 89, 26],⟨areaIndex (0,7,9),true,(25607/200000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 95, 81],⟨areaIndex (0,1,3),true,(6769/20000)⟩⟩, .regular ⟨.polynomial 26,[7, 92, 79],⟨areaIndex (0,1,4),true,(302991/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[96, 93, 6],⟨areaIndex (0,3,4),true,(76649/250000)⟩⟩, .regular ⟨.polynomial 28,[97, 91, 6],⟨areaIndex (0,3,5),true,(63089/200000)⟩⟩,
   .regular ⟨.polynomial 29,[99, 4, 65],⟨areaIndex (0,3,9),true,(62807/200000)⟩⟩, .regular ⟨.polynomial 30,[93, 17, 59],⟨areaIndex (0,5,9),true,(78663/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(78663/250000)⟩, ⟨areaIndex (0,3,9),true,(62807/200000)⟩, ⟨areaIndex (0,3,5),true,(63089/200000)⟩,
   ⟨areaIndex (0,3,4),true,(76649/250000)⟩, ⟨areaIndex (0,1,4),true,(302991/1000000)⟩, ⟨areaIndex (0,1,3),true,(6769/20000)⟩,
   ⟨areaIndex (0,7,9),true,(25607/200000)⟩, ⟨areaIndex (4,5,7),true,(1892/15625)⟩, ⟨areaIndex (3,8,9),false,(646051/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(25889/200000)⟩, ⟨areaIndex (3,4,8),true,(30149/250000)⟩, ⟨areaIndex (2,5,7),false,(626823/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[87, 14, 68],⟨areaIndex (1,3,8),true,(302991/1000000)⟩⟩, .regular ⟨.polynomial 32,[78, 18, 65],⟨areaIndex (2,4,9),true,(302991/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[75, 17, 64],⟨areaIndex (2,5,7),true,(298621/1000000)⟩⟩, .regular ⟨.polynomial 34,[76, 19, 63],⟨areaIndex (2,5,9),true,(2079/6250)⟩⟩,
   .regular ⟨.polynomial 35,[23, 71, 65],⟨areaIndex (3,5,9),true,(314903/1000000)⟩⟩, .regular ⟨.polynomial 36,[12, 69, 66],⟨areaIndex (4,5,9),true,(19193/62500)⟩⟩,
   .regular ⟨.polynomial 2,[106, 102, 7, 103, 34],⟨areaIndex (0,8,9),true,(131347/1000000)⟩⟩, .regular ⟨.polynomial 37,[113, 95, 110, 99, 36],⟨areaIndex (1,2,5),true,(51407/500000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 87, 97, 89, 32],⟨areaIndex (1,2,3),true,(3253/31250)⟩⟩, .regular ⟨.polynomial 3,[11, 96, 110, 97, 38],⟨areaIndex (3,5,7),true,(211/1600)⟩⟩,
   .regular ⟨.polynomial 4,[91, 70, 83, 5, 34],⟨areaIndex (3,5,8),true,(32951/250000)⟩⟩, .regular ⟨.polynomial 7,[107, 72, 11, 75, 34],⟨areaIndex (0,7,9),true,(8181/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(8181/62500)⟩, ⟨areaIndex (3,5,8),true,(32951/250000)⟩, ⟨areaIndex (3,5,7),true,(211/1600)⟩,
   ⟨areaIndex (1,2,3),true,(3253/31250)⟩, ⟨areaIndex (1,2,5),true,(51407/500000)⟩, ⟨areaIndex (0,8,9),true,(131347/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(19193/62500)⟩, ⟨areaIndex (3,5,9),true,(314903/1000000)⟩, ⟨areaIndex (2,5,9),true,(2079/6250)⟩,
   ⟨areaIndex (2,5,7),true,(298621/1000000)⟩, ⟨areaIndex (2,4,9),true,(302991/1000000)⟩, ⟨areaIndex (1,3,8),true,(302991/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[3, 19, 100, 89, 4, 82, 33],⟨areaIndex (1,4,7),true,(95599/1000000)⟩⟩, .regular ⟨.polynomial 12,[113, 107, 2],⟨areaIndex (0,3,5),true,(79451/250000)⟩⟩,
   .regular ⟨.polynomial 13,[115, 2, 81],⟨areaIndex (0,3,9),true,(9903/31250)⟩⟩, .regular ⟨.polynomial 14,[109, 8, 75],⟨areaIndex (0,5,9),true,(317347/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 83, 77],⟨areaIndex (3,5,9),true,(2543/8000)⟩⟩, .regular ⟨.polynomial 18,[20],⟨areaIndex (0,1,3),false,(173351/250000)⟩⟩,
   .regular ⟨.polynomial 18,[23],⟨areaIndex (0,3,4),false,(13231/20000)⟩⟩, .regular ⟨.polynomial 19,[23],⟨areaIndex (1,3,4),false,(697009/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[18],⟨areaIndex (2,4,5),false,(697009/1000000)⟩⟩, .regular ⟨.polynomial 21,[15],⟨areaIndex (2,5,9),false,(43307/62500)⟩⟩,
   .regular ⟨.polynomial 21,[18],⟨areaIndex (4,5,9),false,(4171/6250)⟩⟩, .regular ⟨.polynomial 40,[14],⟨areaIndex (1,2,5),true,(3253/31250)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(3253/31250)⟩, ⟨areaIndex (4,5,9),false,(4171/6250)⟩, ⟨areaIndex (2,5,9),false,(43307/62500)⟩,
   ⟨areaIndex (2,4,5),false,(697009/1000000)⟩, ⟨areaIndex (1,3,4),false,(697009/1000000)⟩, ⟨areaIndex (0,3,4),false,(13231/20000)⟩,
   ⟨areaIndex (0,1,3),false,(173351/250000)⟩, ⟨areaIndex (3,5,9),true,(2543/8000)⟩, ⟨areaIndex (0,5,9),true,(317347/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(9903/31250)⟩, ⟨areaIndex (0,3,5),true,(79451/250000)⟩, ⟨areaIndex (1,4,7),true,(95599/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 111, 125, 37, 10, 112],⟨areaIndex (3,5,7),true,(16963/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[6, 35, 122, 125, 10, 121],⟨areaIndex (0,8,9),true,(14211/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[82, 15, 120, 126, 132, 17, 2],⟨areaIndex (1,2,8),true,(5959/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[82, 94, 15, 128, 133, 18, 116],⟨areaIndex (1,2,7),true,(18969/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[8, 98, 15, 115, 117, 107, 26],⟨areaIndex (2,7,9),true,(60509/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[82, 18, 112, 28, 118, 108, 25],⟨areaIndex (2,8,9),true,(166329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[82, 95, 113, 114, 2, 107, 27],⟨areaIndex (2,7,8),true,(57443/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[51, 101, 108, 111, 4, 30, 115],⟨areaIndex (1,7,8),true,(30097/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[53, 7, 29, 112, 138, 37, 135],⟨areaIndex (0,1,7),true,(43453/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[12, 98, 106, 109, 139, 37, 136],⟨areaIndex (0,1,8),true,(60509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[60, 98, 5, 111, 13, 12],⟨areaIndex (2,5,7),false,(37911/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[0, 97, 4, 108, 117, 106, 105],⟨areaIndex (3,4,8),true,(121517/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(121517/1000000)⟩, ⟨areaIndex (2,5,7),false,(37911/62500)⟩, ⟨areaIndex (0,1,8),true,(60509/500000)⟩,
   ⟨areaIndex (0,1,7),true,(43453/250000)⟩, ⟨areaIndex (1,7,8),true,(30097/250000)⟩, ⟨areaIndex (2,7,8),true,(57443/500000)⟩,
   ⟨areaIndex (2,8,9),true,(166329/1000000)⟩, ⟨areaIndex (2,7,9),true,(60509/500000)⟩, ⟨areaIndex (1,2,7),true,(18969/200000)⟩,
   ⟨areaIndex (1,2,8),true,(5959/62500)⟩, ⟨areaIndex (0,8,9),true,(14211/100000)⟩, ⟨areaIndex (3,5,7),true,(16963/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[14, 96, 6, 109, 117, 19],⟨areaIndex (3,5,8),true,(135809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,9, false⟩,[15, 97, 7, 110, 87, 59],⟨areaIndex (3,8,9),false,(64219/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[0, 97, 105, 106, 109, 103, 32],⟨areaIndex (4,5,7),true,(124003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,9, false⟩,[16, 100, 103, 0, 135, 23],⟨areaIndex (0,7,9),true,(17617/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,5, false⟩,[17, 101, 104, 1, 19, 18],⟨areaIndex (2,5,7),false,(149779/250000)⟩⟩, .regular ⟨.polynomial 25,[8, 142, 128],⟨areaIndex (0,1,3),true,(89953/250000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 139, 126],⟨areaIndex (0,1,4),true,(153509/500000)⟩⟩, .regular ⟨.polynomial 27,[143, 140, 7],⟨areaIndex (0,3,4),true,(307517/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[144, 138, 7],⟨areaIndex (0,3,5),true,(321809/1000000)⟩⟩, .regular ⟨.polynomial 29,[146, 5, 112],⟨areaIndex (0,3,9),true,(40867/125000)⟩⟩,
   .regular ⟨.polynomial 30,[140, 20, 106],⟨areaIndex (0,5,9),true,(32811/100000)⟩⟩, .regular ⟨.polynomial 31,[134, 15, 115],⟨areaIndex (1,3,8),true,(76597/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(76597/250000)⟩, ⟨areaIndex (0,5,9),true,(32811/100000)⟩, ⟨areaIndex (0,3,9),true,(40867/125000)⟩,
   ⟨areaIndex (0,3,5),true,(321809/1000000)⟩, ⟨areaIndex (0,3,4),true,(307517/1000000)⟩, ⟨areaIndex (0,1,4),true,(153509/500000)⟩,
   ⟨areaIndex (0,1,3),true,(89953/250000)⟩, ⟨areaIndex (2,5,7),false,(149779/250000)⟩, ⟨areaIndex (0,7,9),true,(17617/125000)⟩,
   ⟨areaIndex (4,5,7),true,(124003/1000000)⟩, ⟨areaIndex (3,8,9),false,(64219/100000)⟩, ⟨areaIndex (3,5,8),true,(135809/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 32,[125, 19, 112],⟨areaIndex (2,4,9),true,(153509/500000)⟩⟩, .regular ⟨.polynomial 33,[122, 18, 111],⟨areaIndex (2,5,7),true,(150443/500000)⟩⟩,
   .regular ⟨.polynomial 34,[123, 20, 110],⟨areaIndex (2,5,9),true,(352329/1000000)⟩⟩, .regular ⟨.polynomial 35,[26, 118, 112],⟨areaIndex (3,5,9),true,(40213/125000)⟩⟩,
   .regular ⟨.polynomial 36,[13, 116, 113],⟨areaIndex (4,5,9),true,(310003/1000000)⟩⟩, .regular ⟨.polynomial 2,[153, 149, 7, 150, 34],⟨areaIndex (0,8,9),true,(71761/500000)⟩⟩,
   .regular ⟨.polynomial 37,[160, 142, 157, 45, 36],⟨areaIndex (1,2,5),true,(107041/1000000)⟩⟩, .regular ⟨.polynomial 38,[0, 134, 144, 136, 33],⟨areaIndex (1,2,3),true,(13439/125000)⟩⟩,
   .regular ⟨.polynomial 3,[11, 143, 157, 144, 38],⟨areaIndex (3,5,7),true,(136241/1000000)⟩⟩, .regular ⟨.polynomial 4,[138, 117, 130, 5, 35],⟨areaIndex (3,5,8),true,(136323/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[154, 119, 11, 122, 35],⟨areaIndex (0,7,9),true,(35609/250000)⟩⟩, .regular ⟨.polynomial 39,[3, 20, 147, 136, 4, 129, 80],⟨areaIndex (1,4,7),true,(48417/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(48417/500000)⟩, ⟨areaIndex (0,7,9),true,(35609/250000)⟩, ⟨areaIndex (3,5,8),true,(136323/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(136241/1000000)⟩, ⟨areaIndex (1,2,3),true,(13439/125000)⟩, ⟨areaIndex (1,2,5),true,(107041/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(71761/500000)⟩, ⟨areaIndex (4,5,9),true,(310003/1000000)⟩, ⟨areaIndex (3,5,9),true,(40213/125000)⟩,
   ⟨areaIndex (2,5,9),true,(352329/1000000)⟩, ⟨areaIndex (2,5,7),true,(150443/500000)⟩, ⟨areaIndex (2,4,9),true,(153509/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 12,[160, 154, 2],⟨areaIndex (0,3,5),true,(322323/1000000)⟩⟩, .regular ⟨.polynomial 13,[162, 2, 128],⟨areaIndex (0,3,9),true,(82109/250000)⟩⟩,
   .regular ⟨.polynomial 14,[156, 8, 122],⟨areaIndex (0,5,9),true,(164761/500000)⟩⟩, .regular ⟨.polynomial 16,[6, 130, 124],⟨areaIndex (3,5,9),true,(322241/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[20],⟨areaIndex (0,1,3),false,(692483/1000000)⟩⟩, .regular ⟨.polynomial 18,[23],⟨areaIndex (0,3,4),false,(160047/250000)⟩⟩,
   .regular ⟨.polynomial 19,[23],⟨areaIndex (1,3,4),false,(346491/500000)⟩⟩, .regular ⟨.polynomial 20,[18],⟨areaIndex (2,4,5),false,(346491/500000)⟩⟩,
   .regular ⟨.polynomial 21,[15],⟨areaIndex (2,5,9),false,(689997/1000000)⟩⟩, .regular ⟨.polynomial 21,[18],⟨areaIndex (4,5,9),false,(647671/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[17],⟨areaIndex (3,4,9),false,(285067/500000)⟩⟩, .regular ⟨.polynomial 40,[15],⟨areaIndex (1,2,5),true,(13439/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(13439/125000)⟩, ⟨areaIndex (3,4,9),false,(285067/500000)⟩, ⟨areaIndex (4,5,9),false,(647671/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(689997/1000000)⟩, ⟨areaIndex (2,4,5),false,(346491/500000)⟩, ⟨areaIndex (1,3,4),false,(346491/500000)⟩,
   ⟨areaIndex (0,3,4),false,(160047/250000)⟩, ⟨areaIndex (0,1,3),false,(692483/1000000)⟩, ⟨areaIndex (3,5,9),true,(322241/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(164761/500000)⟩, ⟨areaIndex (0,3,9),true,(82109/250000)⟩, ⟨areaIndex (0,3,5),true,(322323/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[7, 159, 173, 39, 11, 160],⟨areaIndex (3,5,7),true,(136491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[7, 37, 170, 173, 11, 169],⟨areaIndex (0,8,9),true,(148529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, false⟩,[8, 38, 171, 174, 129, 3],⟨areaIndex (3,8,9),false,(320633/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[131, 17, 169, 175, 181, 19, 3],⟨areaIndex (1,2,8),true,(48033/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[131, 143, 17, 177, 182, 20, 165],⟨areaIndex (1,2,7),true,(47813/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[10, 147, 17, 164, 166, 156, 28],⟨areaIndex (2,7,9),true,(121721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[131, 20, 161, 30, 167, 157, 27],⟨areaIndex (2,8,9),true,(43311/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[131, 144, 162, 163, 2, 156, 29],⟨areaIndex (2,7,8),true,(115207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[100, 150, 157, 160, 4, 32, 164],⟨areaIndex (1,7,8),true,(120919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[102, 8, 31, 161, 187, 39, 184],⟨areaIndex (0,1,7),true,(181511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[14, 147, 155, 158, 188, 39, 185],⟨areaIndex (0,1,8),true,(121721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[42, 145, 3, 156, 165, 154, 153],⟨areaIndex (3,4,8),true,(7617/62500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(7617/62500)⟩, ⟨areaIndex (0,1,8),true,(121721/1000000)⟩, ⟨areaIndex (0,1,7),true,(181511/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(120919/1000000)⟩, ⟨areaIndex (2,7,8),true,(115207/1000000)⟩, ⟨areaIndex (2,8,9),true,(43311/250000)⟩,
   ⟨areaIndex (2,7,9),true,(121721/1000000)⟩, ⟨areaIndex (1,2,7),true,(47813/500000)⟩, ⟨areaIndex (1,2,8),true,(48033/500000)⟩,
   ⟨areaIndex (3,8,9),false,(320633/500000)⟩, ⟨areaIndex (0,8,9),true,(148529/1000000)⟩, ⟨areaIndex (3,5,7),true,(136491/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[15, 144, 5, 157, 165, 20],⟨areaIndex (3,5,8),true,(34243/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[107, 146, 152, 12, 29, 13, 174],⟨areaIndex (1,2,7),true,(96429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[11, 145, 153, 154, 157, 151, 33],⟨areaIndex (4,5,7),true,(12447/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,9, false⟩,[17, 148, 151, 0, 183, 24],⟨areaIndex (0,7,9),true,(18371/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,5, false⟩,[18, 149, 152, 1, 20, 19],⟨areaIndex (2,5,7),false,(592903/1000000)⟩⟩, .regular ⟨.polynomial 25,[7, 190, 176],⟨areaIndex (0,1,3),true,(367511/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 187, 174],⟨areaIndex (0,1,4),true,(307721/1000000)⟩⟩, .regular ⟨.polynomial 27,[191, 188, 7],⟨areaIndex (0,3,4),true,(9621/31250)⟩⟩,
   .regular ⟨.polynomial 28,[192, 186, 7],⟨areaIndex (0,3,5),true,(80743/250000)⟩⟩, .regular ⟨.polynomial 29,[194, 5, 160],⟨areaIndex (0,3,9),true,(41621/125000)⟩⟩,
   .regular ⟨.polynomial 30,[188, 20, 154],⟨areaIndex (0,5,9),true,(334529/1000000)⟩⟩, .regular ⟨.polynomial 31,[182, 14, 163],⟨areaIndex (1,3,8),true,(306919/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(306919/1000000)⟩, ⟨areaIndex (0,5,9),true,(334529/1000000)⟩, ⟨areaIndex (0,3,9),true,(41621/125000)⟩,
   ⟨areaIndex (0,3,5),true,(80743/250000)⟩, ⟨areaIndex (0,3,4),true,(9621/31250)⟩, ⟨areaIndex (0,1,4),true,(307721/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(367511/1000000)⟩, ⟨areaIndex (2,5,7),false,(592903/1000000)⟩, ⟨areaIndex (0,7,9),true,(18371/125000)⟩,
   ⟨areaIndex (4,5,7),true,(12447/100000)⟩, ⟨areaIndex (1,2,7),true,(96429/1000000)⟩, ⟨areaIndex (3,5,8),true,(34243/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 32,[173, 18, 160],⟨areaIndex (2,4,9),true,(307721/1000000)⟩⟩, .regular ⟨.polynomial 33,[170, 17, 159],⟨areaIndex (2,5,7),true,(301207/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[171, 19, 158],⟨areaIndex (2,5,9),true,(89811/250000)⟩⟩, .regular ⟨.polynomial 35,[26, 166, 160],⟨areaIndex (3,5,9),true,(322491/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[13, 164, 161],⟨areaIndex (4,5,9),true,(31047/100000)⟩⟩, .regular ⟨.polynomial 2,[201, 197, 7, 198, 35],⟨areaIndex (0,8,9),true,(149187/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[208, 190, 205, 46, 37],⟨areaIndex (1,2,5),true,(53821/500000)⟩⟩, .regular ⟨.polynomial 38,[0, 182, 192, 184, 34],⟨areaIndex (1,2,3),true,(108047/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[11, 191, 205, 192, 39],⟨areaIndex (3,5,7),true,(68289/500000)⟩⟩, .regular ⟨.polynomial 4,[186, 165, 178, 5, 36],⟨areaIndex (3,5,8),true,(27401/200000)⟩⟩,
   .regular ⟨.polynomial 7,[202, 167, 11, 170, 36],⟨areaIndex (0,7,9),true,(147687/1000000)⟩⟩, .regular ⟨.polynomial 39,[3, 20, 195, 184, 4, 177, 128],⟨areaIndex (1,4,7),true,(1516/15625)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(1516/15625)⟩, ⟨areaIndex (0,7,9),true,(147687/1000000)⟩, ⟨areaIndex (3,5,8),true,(27401/200000)⟩,
   ⟨areaIndex (3,5,7),true,(68289/500000)⟩, ⟨areaIndex (1,2,3),true,(108047/1000000)⟩, ⟨areaIndex (1,2,5),true,(53821/500000)⟩,
   ⟨areaIndex (0,8,9),true,(149187/1000000)⟩, ⟨areaIndex (4,5,9),true,(31047/100000)⟩, ⟨areaIndex (3,5,9),true,(322491/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(89811/250000)⟩, ⟨areaIndex (2,5,7),true,(301207/1000000)⟩, ⟨areaIndex (2,4,9),true,(307721/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 12,[208, 202, 2],⟨areaIndex (0,3,5),true,(64601/200000)⟩⟩, .regular ⟨.polynomial 13,[210, 2, 176],⟨areaIndex (0,3,9),true,(333687/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[204, 8, 170],⟨areaIndex (0,5,9),true,(335187/1000000)⟩⟩, .regular ⟨.polynomial 16,[6, 178, 172],⟨areaIndex (3,5,9),true,(161289/500000)⟩⟩,
   .regular ⟨.polynomial 18,[20],⟨areaIndex (0,1,3),false,(21629/31250)⟩⟩, .regular ⟨.polynomial 18,[23],⟨areaIndex (0,3,4),false,(632489/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[23],⟨areaIndex (1,3,4),false,(692279/1000000)⟩⟩, .regular ⟨.polynomial 20,[18],⟨areaIndex (2,4,5),false,(692279/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[15],⟨areaIndex (2,5,9),false,(68953/100000)⟩⟩, .regular ⟨.polynomial 21,[18],⟨areaIndex (4,5,9),false,(160189/250000)⟩⟩,
   .regular ⟨.polynomial 41,[17],⟨areaIndex (3,4,9),false,(569667/1000000)⟩⟩, .regular ⟨.polynomial 40,[15],⟨areaIndex (1,2,5),true,(108047/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(108047/1000000)⟩, ⟨areaIndex (3,4,9),false,(569667/1000000)⟩, ⟨areaIndex (4,5,9),false,(160189/250000)⟩,
   ⟨areaIndex (2,5,9),false,(68953/100000)⟩, ⟨areaIndex (2,4,5),false,(692279/1000000)⟩, ⟨areaIndex (1,3,4),false,(692279/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(632489/1000000)⟩, ⟨areaIndex (0,1,3),false,(21629/31250)⟩, ⟨areaIndex (3,5,9),true,(161289/500000)⟩,
   ⟨areaIndex (0,5,9),true,(335187/1000000)⟩, ⟨areaIndex (0,3,9),true,(333687/1000000)⟩, ⟨areaIndex (0,3,5),true,(64601/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[7, 207, 221, 38, 11, 208],⟨areaIndex (3,5,7),true,(136653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[7, 37, 218, 221, 11, 217],⟨areaIndex (0,8,9),true,(151109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, false⟩,[8, 38, 219, 222, 177, 3],⟨areaIndex (3,8,9),false,(319711/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[179, 17, 217, 223, 229, 19, 3],⟨areaIndex (1,2,8),true,(96179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[9, 194, 16, 211, 213, 203, 27],⟨areaIndex (2,7,9),true,(24369/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[178, 19, 208, 29, 214, 204, 26],⟨areaIndex (2,8,9),true,(87763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[178, 191, 209, 210, 40, 203, 28],⟨areaIndex (2,7,8),true,(57663/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[147, 197, 204, 207, 3, 31, 211],⟨areaIndex (1,7,8),true,(60501/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[149, 7, 30, 208, 234, 38, 231],⟨areaIndex (0,1,7),true,(92081/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[13, 194, 202, 205, 235, 38, 232],⟨areaIndex (0,1,8),true,(24369/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[41, 192, 3, 203, 212, 201, 200],⟨areaIndex (3,4,8),true,(4887/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[14, 191, 5, 204, 212, 19],⟨areaIndex (3,5,8),true,(13711/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(13711/100000)⟩, ⟨areaIndex (3,4,8),true,(4887/40000)⟩, ⟨areaIndex (0,1,8),true,(24369/200000)⟩,
   ⟨areaIndex (0,1,7),true,(92081/500000)⟩, ⟨areaIndex (1,7,8),true,(60501/500000)⟩, ⟨areaIndex (2,7,8),true,(57663/500000)⟩,
   ⟨areaIndex (2,8,9),true,(87763/500000)⟩, ⟨areaIndex (2,7,9),true,(24369/200000)⟩, ⟨areaIndex (1,2,8),true,(96179/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(319711/500000)⟩, ⟨areaIndex (0,8,9),true,(151109/1000000)⟩, ⟨areaIndex (3,5,7),true,(136653/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[154, 193, 199, 11, 28, 12, 221],⟨areaIndex (1,2,7),true,(19311/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[10, 192, 200, 201, 204, 198, 32],⟨areaIndex (4,5,7),true,(124629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,9, false⟩,[16, 195, 198, 0, 230, 23],⟨areaIndex (0,7,9),true,(149377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,2,5, false⟩,[17, 196, 199, 1, 19, 18],⟨areaIndex (2,5,7),false,(591267/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 237, 223],⟨areaIndex (0,1,3),true,(185081/500000)⟩⟩, .regular ⟨.polynomial 26,[7, 234, 221],⟨areaIndex (0,1,4),true,(61569/200000)⟩⟩,
   .regular ⟨.polynomial 27,[238, 235, 7],⟨areaIndex (0,3,4),true,(12327/40000)⟩⟩, .regular ⟨.polynomial 28,[239, 233, 7],⟨areaIndex (0,3,5),true,(32311/100000)⟩⟩,
   .regular ⟨.polynomial 29,[241, 5, 207],⟨areaIndex (0,3,9),true,(335377/1000000)⟩⟩, .regular ⟨.polynomial 30,[235, 19, 201],⟨areaIndex (0,5,9),true,(337109/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[229, 14, 210],⟨areaIndex (1,3,8),true,(153501/500000)⟩⟩, .regular ⟨.polynomial 32,[220, 18, 207],⟨areaIndex (2,4,9),true,(61569/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(61569/200000)⟩, ⟨areaIndex (1,3,8),true,(153501/500000)⟩, ⟨areaIndex (0,5,9),true,(337109/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(335377/1000000)⟩, ⟨areaIndex (0,3,5),true,(32311/100000)⟩, ⟨areaIndex (0,3,4),true,(12327/40000)⟩,
   ⟨areaIndex (0,1,4),true,(61569/200000)⟩, ⟨areaIndex (0,1,3),true,(185081/500000)⟩, ⟨areaIndex (2,5,7),false,(591267/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(149377/1000000)⟩, ⟨areaIndex (4,5,7),true,(124629/1000000)⟩, ⟨areaIndex (1,2,7),true,(19311/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 33,[217, 17, 206],⟨areaIndex (2,5,7),true,(150663/500000)⟩⟩, .regular ⟨.polynomial 34,[218, 19, 205],⟨areaIndex (2,5,9),true,(180763/500000)⟩⟩,
   .regular ⟨.polynomial 35,[25, 213, 207],⟨areaIndex (3,5,9),true,(322653/1000000)⟩⟩, .regular ⟨.polynomial 36,[13, 211, 208],⟨areaIndex (4,5,9),true,(310629/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[248, 244, 7, 245, 34],⟨areaIndex (0,8,9),true,(151357/1000000)⟩⟩, .regular ⟨.polynomial 38,[29, 228, 238, 230, 32],⟨areaIndex (1,2,3),true,(4327/40000)⟩⟩,
   .regular ⟨.polynomial 3,[10, 237, 251, 238, 37],⟨areaIndex (3,5,7),true,(136667/1000000)⟩⟩, .regular ⟨.polynomial 4,[232, 211, 224, 4, 34],⟨areaIndex (3,5,8),true,(857/6250)⟩⟩,
   .regular ⟨.polynomial 7,[248, 213, 10, 216, 34],⟨areaIndex (0,7,9),true,(18707/125000)⟩⟩, .regular ⟨.polynomial 39,[3, 19, 241, 230, 33, 223, 174],⟨areaIndex (1,4,7),true,(48551/500000)⟩⟩,
   .regular ⟨.polynomial 12,[254, 248, 2],⟨areaIndex (0,3,5),true,(4039/12500)⟩⟩, .regular ⟨.polynomial 13,[256, 2, 222],⟨areaIndex (0,3,9),true,(41957/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(41957/125000)⟩, ⟨areaIndex (0,3,5),true,(4039/12500)⟩, ⟨areaIndex (1,4,7),true,(48551/500000)⟩,
   ⟨areaIndex (0,7,9),true,(18707/125000)⟩, ⟨areaIndex (3,5,8),true,(857/6250)⟩, ⟨areaIndex (3,5,7),true,(136667/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(4327/40000)⟩, ⟨areaIndex (0,8,9),true,(151357/1000000)⟩, ⟨areaIndex (4,5,9),true,(310629/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(322653/1000000)⟩, ⟨areaIndex (2,5,9),true,(180763/500000)⟩, ⟨areaIndex (2,5,7),true,(150663/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 14,[250, 7, 216],⟨areaIndex (0,5,9),true,(337357/1000000)⟩⟩, .regular ⟨.polynomial 16,[6, 224, 218],⟨areaIndex (3,5,9),true,(322667/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[19],⟨areaIndex (0,1,3),false,(27673/40000)⟩⟩, .regular ⟨.polynomial 18,[22],⟨areaIndex (0,3,4),false,(314919/500000)⟩⟩,
   .regular ⟨.polynomial 19,[22],⟨areaIndex (1,3,4),false,(138431/200000)⟩⟩, .regular ⟨.polynomial 20,[17],⟨areaIndex (2,4,5),false,(138431/200000)⟩⟩,
   .regular ⟨.polynomial 21,[14],⟨areaIndex (2,5,9),false,(689371/1000000)⟩⟩, .regular ⟨.polynomial 21,[17],⟨areaIndex (4,5,9),false,(319237/500000)⟩⟩,
   .regular ⟨.polynomial 41,[16],⟨areaIndex (3,4,9),false,(142377/250000)⟩⟩, .regular ⟨.polynomial 40,[15],⟨areaIndex (1,2,5),true,(4327/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[7, 253, 267, 37, 11, 254],⟨areaIndex (3,5,7),true,(17091/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[7, 36, 264, 267, 11, 263],⟨areaIndex (0,8,9),true,(30407/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(30407/200000)⟩, ⟨areaIndex (3,5,7),true,(17091/125000)⟩, ⟨areaIndex (1,2,5),true,(4327/40000)⟩,
   ⟨areaIndex (3,4,9),false,(142377/250000)⟩, ⟨areaIndex (4,5,9),false,(319237/500000)⟩, ⟨areaIndex (2,5,9),false,(689371/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(138431/200000)⟩, ⟨areaIndex (1,3,4),false,(138431/200000)⟩, ⟨areaIndex (0,3,4),false,(314919/500000)⟩,
   ⟨areaIndex (0,1,3),false,(27673/40000)⟩, ⟨areaIndex (3,5,9),true,(322667/1000000)⟩, ⟨areaIndex (0,5,9),true,(337357/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,3,9, false⟩,[8, 37, 265, 268, 223, 3],⟨areaIndex (3,8,9),false,(638777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[225, 17, 263, 269, 275, 19, 3],⟨areaIndex (1,2,8),true,(48103/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[9, 240, 16, 257, 259, 249, 26],⟨areaIndex (2,7,9),true,(121867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[224, 19, 254, 28, 260, 250, 25],⟨areaIndex (2,8,9),true,(2754/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[224, 237, 255, 256, 39, 249, 27],⟨areaIndex (2,7,8),true,(115351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[193, 243, 250, 253, 3, 30, 257],⟨areaIndex (1,7,8),true,(121017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[195, 7, 29, 254, 280, 37, 277],⟨areaIndex (0,1,7),true,(185079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[13, 240, 248, 251, 281, 37, 278],⟨areaIndex (0,1,8),true,(121867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[40, 238, 3, 249, 258, 247, 246],⟨areaIndex (3,4,8),true,(24451/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[14, 237, 5, 250, 258, 19],⟨areaIndex (3,5,8),true,(68577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[200, 239, 245, 11, 28, 12, 267],⟨areaIndex (1,2,7),true,(19317/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[10, 238, 246, 247, 250, 244, 31],⟨areaIndex (4,5,7),true,(31171/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(31171/250000)⟩, ⟨areaIndex (1,2,7),true,(19317/200000)⟩, ⟨areaIndex (3,5,8),true,(68577/500000)⟩,
   ⟨areaIndex (3,4,8),true,(24451/200000)⟩, ⟨areaIndex (0,1,8),true,(121867/1000000)⟩, ⟨areaIndex (0,1,7),true,(185079/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(121017/1000000)⟩, ⟨areaIndex (2,7,8),true,(115351/1000000)⟩, ⟨areaIndex (2,8,9),true,(2754/15625)⟩,
   ⟨areaIndex (2,7,9),true,(121867/1000000)⟩, ⟨areaIndex (1,2,8),true,(48103/500000)⟩, ⟨areaIndex (3,8,9),false,(638777/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,0,9, false⟩,[16, 241, 244, 0, 276, 23],⟨areaIndex (0,7,9),true,(150227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,2,5, false⟩,[17, 242, 245, 1, 19, 18],⟨areaIndex (2,5,7),false,(590793/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 283, 269],⟨areaIndex (0,1,3),true,(371079/1000000)⟩⟩, .regular ⟨.polynomial 26,[7, 280, 267],⟨areaIndex (0,1,4),true,(307867/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[284, 281, 7],⟨areaIndex (0,3,4),true,(61651/200000)⟩⟩, .regular ⟨.polynomial 28,[285, 279, 7],⟨areaIndex (0,3,5),true,(161577/500000)⟩⟩,
   .regular ⟨.polynomial 29,[287, 5, 253],⟨areaIndex (0,3,9),true,(336227/1000000)⟩⟩, .regular ⟨.polynomial 30,[281, 19, 247],⟨areaIndex (0,5,9),true,(67607/200000)⟩⟩,
   .regular ⟨.polynomial 31,[275, 14, 256],⟨areaIndex (1,3,8),true,(307017/1000000)⟩⟩, .regular ⟨.polynomial 32,[266, 18, 253],⟨areaIndex (2,4,9),true,(307867/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[263, 17, 252],⟨areaIndex (2,5,7),true,(301351/1000000)⟩⟩, .regular ⟨.polynomial 34,[264, 19, 251],⟨areaIndex (2,5,9),true,(22641/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(22641/62500)⟩, ⟨areaIndex (2,5,7),true,(301351/1000000)⟩, ⟨areaIndex (2,4,9),true,(307867/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(307017/1000000)⟩, ⟨areaIndex (0,5,9),true,(67607/200000)⟩, ⟨areaIndex (0,3,9),true,(336227/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(161577/500000)⟩, ⟨areaIndex (0,3,4),true,(61651/200000)⟩, ⟨areaIndex (0,1,4),true,(307867/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(371079/1000000)⟩, ⟨areaIndex (2,5,7),false,(590793/1000000)⟩, ⟨areaIndex (0,7,9),true,(150227/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 35,[25, 259, 253],⟨areaIndex (3,5,9),true,(40341/125000)⟩⟩, .regular ⟨.polynomial 36,[13, 257, 254],⟨areaIndex (4,5,9),true,(77671/250000)⟩⟩,
   .regular ⟨.polynomial 2,[294, 290, 7, 291, 34],⟨areaIndex (0,8,9),true,(3803/25000)⟩⟩, .regular ⟨.polynomial 38,[29, 274, 284, 276, 32],⟨areaIndex (1,2,3),true,(108217/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[10, 283, 297, 284, 37],⟨areaIndex (3,5,7),true,(136733/1000000)⟩⟩, .regular ⟨.polynomial 4,[278, 257, 270, 4, 34],⟨areaIndex (3,5,8),true,(68581/500000)⟩⟩,
   .regular ⟨.polynomial 7,[294, 259, 10, 262, 34],⟨areaIndex (0,7,9),true,(75163/500000)⟩⟩, .regular ⟨.polynomial 39,[3, 19, 287, 276, 33, 269, 220],⟨areaIndex (1,4,7),true,(12141/125000)⟩⟩,
   .regular ⟨.polynomial 12,[300, 294, 2],⟨areaIndex (0,3,5),true,(161581/500000)⟩⟩, .regular ⟨.polynomial 13,[302, 2, 268],⟨areaIndex (0,3,9),true,(168163/500000)⟩⟩,
   .regular ⟨.polynomial 14,[296, 7, 262],⟨areaIndex (0,5,9),true,(8453/25000)⟩⟩, .regular ⟨.polynomial 16,[6, 270, 264],⟨areaIndex (3,5,9),true,(322733/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(322733/1000000)⟩, ⟨areaIndex (0,5,9),true,(8453/25000)⟩, ⟨areaIndex (0,3,9),true,(168163/500000)⟩,
   ⟨areaIndex (0,3,5),true,(161581/500000)⟩, ⟨areaIndex (1,4,7),true,(12141/125000)⟩, ⟨areaIndex (0,7,9),true,(75163/500000)⟩,
   ⟨areaIndex (3,5,8),true,(68581/500000)⟩, ⟨areaIndex (3,5,7),true,(136733/1000000)⟩, ⟨areaIndex (1,2,3),true,(108217/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(3803/25000)⟩, ⟨areaIndex (4,5,9),true,(77671/250000)⟩, ⟨areaIndex (3,5,9),true,(40341/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 18,[19],⟨areaIndex (0,1,3),false,(138349/200000)⟩⟩, .regular ⟨.polynomial 18,[22],⟨areaIndex (0,3,4),false,(628921/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[22],⟨areaIndex (1,3,4),false,(692133/1000000)⟩⟩, .regular ⟨.polynomial 20,[17],⟨areaIndex (2,4,5),false,(692133/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[14],⟨areaIndex (2,5,9),false,(172329/250000)⟩⟩, .regular ⟨.polynomial 21,[17],⟨areaIndex (4,5,9),false,(39859/62500)⟩⟩,
   .regular ⟨.polynomial 41,[16],⟨areaIndex (3,4,9),false,(569453/1000000)⟩⟩, .regular ⟨.polynomial 40,[15],⟨areaIndex (1,2,5),true,(108217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[7, 299, 313, 37, 11, 300],⟨areaIndex (3,5,7),true,(136749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[7, 36, 310, 313, 11, 309],⟨areaIndex (0,8,9),true,(38089/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, false⟩,[8, 37, 311, 314, 269, 3],⟨areaIndex (3,8,9),false,(79819/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[271, 17, 309, 315, 321, 19, 3],⟨areaIndex (1,2,8),true,(19243/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(19243/200000)⟩, ⟨areaIndex (3,8,9),false,(79819/125000)⟩, ⟨areaIndex (0,8,9),true,(38089/250000)⟩,
   ⟨areaIndex (3,5,7),true,(136749/1000000)⟩, ⟨areaIndex (1,2,5),true,(108217/1000000)⟩, ⟨areaIndex (3,4,9),false,(569453/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(39859/62500)⟩, ⟨areaIndex (2,5,9),false,(172329/250000)⟩, ⟨areaIndex (2,4,5),false,(692133/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(692133/1000000)⟩, ⟨areaIndex (0,3,4),false,(628921/1000000)⟩, ⟨areaIndex (0,1,3),false,(138349/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[9, 286, 16, 303, 305, 295, 26],⟨areaIndex (2,7,9),true,(121871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[270, 19, 300, 28, 306, 296, 25],⟨areaIndex (2,8,9),true,(88243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[270, 283, 301, 302, 39, 295, 27],⟨areaIndex (2,7,8),true,(115357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[239, 289, 296, 299, 3, 30, 303],⟨areaIndex (1,7,8),true,(6051/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[241, 7, 29, 300, 326, 37, 323],⟨areaIndex (0,1,7),true,(185391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[39, 283, 2, 294, 303, 292, 291],⟨areaIndex (3,4,8),true,(122279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[13, 282, 4, 295, 303, 18],⟨areaIndex (3,5,8),true,(137173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[245, 284, 290, 10, 27, 11, 312],⟨areaIndex (1,2,7),true,(19319/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[9, 283, 291, 292, 295, 289, 30],⟨areaIndex (4,5,7),true,(124703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,9, false⟩,[15, 286, 289, 0, 321, 22],⟨areaIndex (0,7,9),true,(15051/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,5, false⟩,[16, 287, 290, 1, 18, 17],⟨areaIndex (2,5,7),false,(590651/1000000)⟩⟩, .regular ⟨.polynomial 25,[6, 328, 314],⟨areaIndex (0,1,3),true,(371391/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(371391/1000000)⟩, ⟨areaIndex (2,5,7),false,(590651/1000000)⟩, ⟨areaIndex (0,7,9),true,(15051/100000)⟩,
   ⟨areaIndex (4,5,7),true,(124703/1000000)⟩, ⟨areaIndex (1,2,7),true,(19319/200000)⟩, ⟨areaIndex (3,5,8),true,(137173/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(122279/1000000)⟩, ⟨areaIndex (0,1,7),true,(185391/1000000)⟩, ⟨areaIndex (1,7,8),true,(6051/50000)⟩,
   ⟨areaIndex (2,7,8),true,(115357/1000000)⟩, ⟨areaIndex (2,8,9),true,(88243/500000)⟩, ⟨areaIndex (2,7,9),true,(121871/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 27,[328, 325, 6],⟨areaIndex (0,3,4),true,(308279/1000000)⟩⟩, .regular ⟨.polynomial 28,[329, 323, 6],⟨areaIndex (0,3,5),true,(323173/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[331, 4, 297],⟨areaIndex (0,3,9),true,(33651/100000)⟩⟩, .regular ⟨.polynomial 30,[325, 17, 291],⟨areaIndex (0,5,9),true,(84589/250000)⟩⟩,
   .regular ⟨.polynomial 31,[319, 12, 300],⟨areaIndex (1,3,8),true,(15351/50000)⟩⟩, .regular ⟨.polynomial 32,[310, 16, 297],⟨areaIndex (2,4,9),true,(307871/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[307, 15, 296],⟨areaIndex (2,5,7),true,(301357/1000000)⟩⟩, .regular ⟨.polynomial 34,[308, 17, 295],⟨areaIndex (2,5,9),true,(181243/500000)⟩⟩,
   .regular ⟨.polynomial 35,[23, 303, 297],⟨areaIndex (3,5,9),true,(322749/1000000)⟩⟩, .regular ⟨.polynomial 36,[12, 301, 298],⟨areaIndex (4,5,9),true,(310703/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[338, 334, 7, 335, 32],⟨areaIndex (0,8,9),true,(152383/1000000)⟩⟩, .regular ⟨.polynomial 38,[27, 318, 328, 320, 30],⟨areaIndex (1,2,3),true,(13529/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(13529/125000)⟩, ⟨areaIndex (0,8,9),true,(152383/1000000)⟩, ⟨areaIndex (4,5,9),true,(310703/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(322749/1000000)⟩, ⟨areaIndex (2,5,9),true,(181243/500000)⟩, ⟨areaIndex (2,5,7),true,(301357/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(307871/1000000)⟩, ⟨areaIndex (1,3,8),true,(15351/50000)⟩, ⟨areaIndex (0,5,9),true,(84589/250000)⟩,
   ⟨areaIndex (0,3,9),true,(33651/100000)⟩, ⟨areaIndex (0,3,5),true,(323173/1000000)⟩, ⟨areaIndex (0,3,4),true,(308279/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 3,[10, 327, 341, 328, 35],⟨areaIndex (3,5,7),true,(136751/1000000)⟩⟩, .regular ⟨.polynomial 4,[322, 301, 314, 4, 32],⟨areaIndex (3,5,8),true,(17147/125000)⟩⟩,
   .regular ⟨.polynomial 7,[338, 303, 10, 306, 32],⟨areaIndex (0,7,9),true,(9409/62500)⟩⟩, .regular ⟨.polynomial 12,[343, 337, 1],⟨areaIndex (0,3,5),true,(40397/125000)⟩⟩,
   .regular ⟨.polynomial 13,[345, 1, 311],⟨areaIndex (0,3,9),true,(10517/31250)⟩⟩, .regular ⟨.polynomial 14,[339, 6, 305],⟨areaIndex (0,5,9),true,(338383/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 313, 307],⟨areaIndex (3,5,9),true,(322751/1000000)⟩⟩, .regular ⟨.polynomial 18,[18],⟨areaIndex (0,1,3),false,(691721/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[20],⟨areaIndex (0,3,4),false,(628609/1000000)⟩⟩, .regular ⟨.polynomial 20,[15],⟨areaIndex (2,4,5),false,(692129/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[12],⟨areaIndex (2,5,9),false,(689297/1000000)⟩⟩, .regular ⟨.polynomial 21,[15],⟨areaIndex (4,5,9),false,(318757/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(318757/500000)⟩, ⟨areaIndex (2,5,9),false,(689297/1000000)⟩, ⟨areaIndex (2,4,5),false,(692129/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(628609/1000000)⟩, ⟨areaIndex (0,1,3),false,(691721/1000000)⟩, ⟨areaIndex (3,5,9),true,(322751/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(338383/1000000)⟩, ⟨areaIndex (0,3,9),true,(10517/31250)⟩, ⟨areaIndex (0,3,5),true,(40397/125000)⟩,
   ⟨areaIndex (0,7,9),true,(9409/62500)⟩, ⟨areaIndex (3,5,8),true,(17147/125000)⟩, ⟨areaIndex (3,5,7),true,(136751/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 41,[14],⟨areaIndex (3,4,9),false,(284717/500000)⟩⟩, .regular ⟨.polynomial 40,[13],⟨areaIndex (1,2,5),true,(13529/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 341, 355, 33, 10, 342],⟨areaIndex (3,5,7),true,(34189/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[6, 33, 352, 355, 10, 351],⟨areaIndex (0,8,9),true,(9529/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, false⟩,[7, 34, 353, 356, 311, 3],⟨areaIndex (3,8,9),false,(159619/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[310, 15, 340, 24, 346, 336, 21],⟨areaIndex (2,8,9),true,(88279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[310, 323, 341, 342, 34, 335, 23],⟨areaIndex (2,7,8),true,(115359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[280, 4, 24, 339, 365, 31, 362],⟨areaIndex (0,1,7),true,(185497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[33, 322, 1, 333, 342, 331, 330],⟨areaIndex (3,4,8),true,(61143/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[10, 321, 3, 334, 342, 14],⟨areaIndex (3,5,8),true,(6859/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[284, 323, 329, 7, 22, 8, 351],⟨areaIndex (1,2,7),true,(96599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[6, 322, 330, 331, 334, 328, 25],⟨areaIndex (4,5,7),true,(12471/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(12471/100000)⟩, ⟨areaIndex (1,2,7),true,(96599/1000000)⟩, ⟨areaIndex (3,5,8),true,(6859/50000)⟩,
   ⟨areaIndex (3,4,8),true,(61143/500000)⟩, ⟨areaIndex (0,1,7),true,(185497/1000000)⟩, ⟨areaIndex (2,7,8),true,(115359/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(88279/500000)⟩, ⟨areaIndex (3,8,9),false,(159619/250000)⟩, ⟨areaIndex (0,8,9),true,(9529/62500)⟩,
   ⟨areaIndex (3,5,7),true,(34189/250000)⟩, ⟨areaIndex (1,2,5),true,(13529/125000)⟩, ⟨areaIndex (3,4,9),false,(284717/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,0,9, false⟩,[12, 325, 328, 0, 360, 18],⟨areaIndex (0,7,9),true,(150603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,2,5, false⟩,[13, 326, 329, 1, 15, 14],⟨areaIndex (2,5,7),false,(36913/62500)⟩⟩,
   .regular ⟨.polynomial 25,[6, 367, 353],⟨areaIndex (0,1,3),true,(371497/1000000)⟩⟩, .regular ⟨.polynomial 27,[367, 364, 6],⟨areaIndex (0,3,4),true,(154143/500000)⟩⟩,
   .regular ⟨.polynomial 28,[368, 362, 6],⟨areaIndex (0,3,5),true,(16159/50000)⟩⟩, .regular ⟨.polynomial 29,[370, 4, 336],⟨areaIndex (0,3,9),true,(336603/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[364, 14, 330],⟨areaIndex (0,5,9),true,(10577/31250)⟩⟩, .regular ⟨.polynomial 33,[344, 12, 333],⟨areaIndex (2,5,7),true,(301359/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[345, 14, 332],⟨areaIndex (2,5,9),true,(181279/500000)⟩⟩, .regular ⟨.polynomial 36,[9, 337, 334],⟨areaIndex (4,5,9),true,(31071/100000)⟩⟩,
   .regular ⟨.polynomial 2,[374, 370, 4, 371, 25],⟨areaIndex (0,8,9),true,(152473/1000000)⟩⟩, .regular ⟨.polynomial 38,[21, 354, 364, 356, 24],⟨areaIndex (1,2,3),true,(108237/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(108237/1000000)⟩, ⟨areaIndex (0,8,9),true,(152473/1000000)⟩, ⟨areaIndex (4,5,9),true,(31071/100000)⟩,
   ⟨areaIndex (2,5,9),true,(181279/500000)⟩, ⟨areaIndex (2,5,7),true,(301359/1000000)⟩, ⟨areaIndex (0,5,9),true,(10577/31250)⟩,
   ⟨areaIndex (0,3,9),true,(336603/1000000)⟩, ⟨areaIndex (0,3,5),true,(16159/50000)⟩, ⟨areaIndex (0,3,4),true,(154143/500000)⟩,
   ⟨areaIndex (0,1,3),true,(371497/1000000)⟩, ⟨areaIndex (2,5,7),false,(36913/62500)⟩, ⟨areaIndex (0,7,9),true,(150603/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 3,[7, 363, 377, 364, 28],⟨areaIndex (3,5,7),true,(136757/1000000)⟩⟩, .regular ⟨.polynomial 7,[373, 338, 6, 341, 25],⟨areaIndex (0,7,9),true,(75307/500000)⟩⟩,
   .regular ⟨.polynomial 13,[379, 0, 345],⟨areaIndex (0,3,9),true,(168307/500000)⟩⟩, .regular ⟨.polynomial 14,[373, 4, 339],⟨areaIndex (0,5,9),true,(338473/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 347, 341],⟨areaIndex (3,5,9),true,(322757/1000000)⟩⟩, .regular ⟨.polynomial 18,[13],⟨areaIndex (0,1,3),false,(345857/500000)⟩⟩,
   .regular ⟨.polynomial 18,[15],⟨areaIndex (0,3,4),false,(628503/1000000)⟩⟩, .regular ⟨.polynomial 21,[9],⟨areaIndex (2,5,9),false,(68929/100000)⟩⟩,
   .regular ⟨.polynomial 21,[11],⟨areaIndex (4,5,9),false,(318721/500000)⟩⟩, .regular ⟨.polynomial 41,[11],⟨areaIndex (3,4,9),false,(569427/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[10],⟨areaIndex (1,2,5),true,(108237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 374, 388, 27, 18, 375],⟨areaIndex (3,5,7),true,(68379/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(68379/500000)⟩, ⟨areaIndex (1,2,5),true,(108237/1000000)⟩, ⟨areaIndex (3,4,9),false,(569427/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(318721/500000)⟩, ⟨areaIndex (2,5,9),false,(68929/100000)⟩, ⟨areaIndex (0,3,4),false,(628503/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(345857/500000)⟩, ⟨areaIndex (3,5,9),true,(322757/1000000)⟩, ⟨areaIndex (0,5,9),true,(338473/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(168307/500000)⟩, ⟨areaIndex (0,7,9),true,(75307/500000)⟩, ⟨areaIndex (3,5,7),true,(136757/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[5, 27, 385, 388, 9, 384],⟨areaIndex (0,8,9),true,(61/400)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, false⟩,[6, 28, 386, 389, 344, 3],⟨areaIndex (3,8,9),false,(12769/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[346, 28, 384, 390, 396, 14, 3],⟨areaIndex (1,2,8),true,(4811/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[344, 29, 374, 58, 380, 370, 18],⟨areaIndex (2,8,9),true,(176581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[344, 357, 375, 376, 29, 369, 20],⟨areaIndex (2,7,8),true,(721/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[313, 363, 370, 373, 2, 60, 377],⟨areaIndex (1,7,8),true,(121021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[315, 6, 22, 374, 400, 27, 397],⟨areaIndex (0,1,7),true,(185533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[29, 357, 2, 368, 377, 366, 365],⟨areaIndex (3,4,8),true,(7643/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[12, 356, 4, 369, 377, 15],⟨areaIndex (3,5,8),true,(68591/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[7, 356, 364, 365, 368, 362, 23],⟨areaIndex (4,5,7),true,(15589/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,9, false⟩,[13, 359, 362, 0, 394, 18],⟨areaIndex (0,7,9),true,(150633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,2,5, false⟩,[14, 360, 363, 1, 49, 15],⟨areaIndex (2,5,7),false,(118119/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(118119/200000)⟩, ⟨areaIndex (0,7,9),true,(150633/1000000)⟩, ⟨areaIndex (4,5,7),true,(15589/125000)⟩,
   ⟨areaIndex (3,5,8),true,(68591/500000)⟩, ⟨areaIndex (3,4,8),true,(7643/62500)⟩, ⟨areaIndex (0,1,7),true,(185533/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(121021/1000000)⟩, ⟨areaIndex (2,7,8),true,(721/6250)⟩, ⟨areaIndex (2,8,9),true,(176581/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(4811/50000)⟩, ⟨areaIndex (3,8,9),false,(12769/20000)⟩, ⟨areaIndex (0,8,9),true,(61/400)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 25,[5, 401, 387],⟨areaIndex (0,1,3),true,(371533/1000000)⟩⟩, .regular ⟨.polynomial 27,[401, 398, 5],⟨areaIndex (0,3,4),true,(4817/15625)⟩⟩,
   .regular ⟨.polynomial 28,[402, 396, 5],⟨areaIndex (0,3,5),true,(161591/500000)⟩⟩, .regular ⟨.polynomial 29,[404, 4, 370],⟨areaIndex (0,3,9),true,(336633/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[398, 15, 364],⟨areaIndex (0,5,9),true,(677/2000)⟩⟩, .regular ⟨.polynomial 31,[392, 11, 373],⟨areaIndex (1,3,8),true,(307021/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[379, 13, 368],⟨areaIndex (2,5,7),true,(3767/12500)⟩⟩, .regular ⟨.polynomial 34,[380, 15, 367],⟨areaIndex (2,5,9),true,(362581/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 372, 369],⟨areaIndex (4,5,9),true,(38839/125000)⟩⟩, .regular ⟨.polynomial 2,[409, 405, 5, 406, 26],⟨areaIndex (0,8,9),true,(152503/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[406, 371, 5, 374, 25],⟨areaIndex (0,7,9),true,(150637/1000000)⟩⟩, .regular ⟨.polynomial 13,[412, 0, 378],⟨areaIndex (0,3,9),true,(336637/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(336637/1000000)⟩, ⟨areaIndex (0,7,9),true,(150637/1000000)⟩, ⟨areaIndex (0,8,9),true,(152503/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(38839/125000)⟩, ⟨areaIndex (2,5,9),true,(362581/1000000)⟩, ⟨areaIndex (2,5,7),true,(3767/12500)⟩,
   ⟨areaIndex (1,3,8),true,(307021/1000000)⟩, ⟨areaIndex (0,5,9),true,(677/2000)⟩, ⟨areaIndex (0,3,9),true,(336633/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(161591/500000)⟩, ⟨areaIndex (0,3,4),true,(4817/15625)⟩, ⟨areaIndex (0,1,3),true,(371533/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 14,[406, 2, 372],⟨areaIndex (0,5,9),true,(338503/1000000)⟩⟩, .regular ⟨.polynomial 18,[11],⟨areaIndex (0,1,3),false,(10808/15625)⟩⟩,
   .regular ⟨.polynomial 18,[13],⟨areaIndex (0,3,4),false,(628467/1000000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (4,5,9),false,(637419/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[7],⟨areaIndex (3,4,9),false,(22777/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[3, 404, 418, 22, 14, 405],⟨areaIndex (3,5,7),true,(136759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[3, 22, 415, 418, 6, 414],⟨areaIndex (0,8,9),true,(2383/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, false⟩,[4, 23, 416, 419, 374, 2],⟨areaIndex (3,8,9),false,(638441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[373, 23, 403, 14, 409, 399, 12],⟨areaIndex (2,8,9),true,(44147/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[342, 3, 14, 401, 427, 20, 424],⟨areaIndex (0,1,7),true,(37109/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[22, 384, 29, 395, 404, 393, 392],⟨areaIndex (3,4,8),true,(122289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[3, 382, 390, 391, 394, 388, 14],⟨areaIndex (4,5,7),true,(124713/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(124713/1000000)⟩, ⟨areaIndex (3,4,8),true,(122289/1000000)⟩, ⟨areaIndex (0,1,7),true,(37109/200000)⟩,
   ⟨areaIndex (2,8,9),true,(44147/250000)⟩, ⟨areaIndex (3,8,9),false,(638441/1000000)⟩, ⟨areaIndex (0,8,9),true,(2383/15625)⟩,
   ⟨areaIndex (3,5,7),true,(136759/1000000)⟩, ⟨areaIndex (3,4,9),false,(22777/40000)⟩, ⟨areaIndex (4,5,9),false,(637419/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(628467/1000000)⟩, ⟨areaIndex (0,1,3),false,(10808/15625)⟩, ⟨areaIndex (0,5,9),true,(338503/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,0,9, false⟩,[8, 385, 388, 0, 420, 11],⟨areaIndex (0,7,9),true,(150643/1000000)⟩⟩, .regular ⟨.polynomial 25,[3, 426, 412],⟨areaIndex (0,1,3),true,(74309/200000)⟩⟩,
   .regular ⟨.polynomial 29,[427, 1, 393],⟨areaIndex (0,3,9),true,(336643/1000000)⟩⟩, .regular ⟨.polynomial 30,[421, 8, 387],⟨areaIndex (0,5,9),true,(21157/62500)⟩⟩,
   .regular ⟨.polynomial 34,[401, 7, 388],⟨areaIndex (2,5,9),true,(90647/250000)⟩⟩, .regular ⟨.polynomial 35,[11, 396, 390],⟨areaIndex (3,5,9),true,(322759/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 394, 391],⟨areaIndex (4,5,9),true,(310713/1000000)⟩⟩, .regular ⟨.polynomial 2,[431, 427, 4, 428, 16],⟨areaIndex (0,8,9),true,(152513/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[428, 393, 4, 396, 16],⟨areaIndex (0,7,9),true,(37661/250000)⟩⟩, .regular ⟨.polynomial 13,[434, 0, 400],⟨areaIndex (0,3,9),true,(84161/250000)⟩⟩,
   .regular ⟨.polynomial 14,[428, 2, 394],⟨areaIndex (0,5,9),true,(338513/1000000)⟩⟩, .regular ⟨.polynomial 18,[9],⟨areaIndex (0,3,4),false,(125691/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(125691/200000)⟩, ⟨areaIndex (0,5,9),true,(338513/1000000)⟩, ⟨areaIndex (0,3,9),true,(84161/250000)⟩,
   ⟨areaIndex (0,7,9),true,(37661/250000)⟩, ⟨areaIndex (0,8,9),true,(152513/1000000)⟩, ⟨areaIndex (4,5,9),true,(310713/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(322759/1000000)⟩, ⟨areaIndex (2,5,9),true,(90647/250000)⟩, ⟨areaIndex (0,5,9),true,(21157/62500)⟩,
   ⟨areaIndex (0,3,9),true,(336643/1000000)⟩, ⟨areaIndex (0,1,3),true,(74309/200000)⟩, ⟨areaIndex (0,7,9),true,(150643/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 21,[5],⟨areaIndex (2,5,9),false,(689287/1000000)⟩⟩, .regular ⟨.polynomial 21,[8],⟨areaIndex (4,5,9),false,(159353/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[2, 15, 435, 438, 4, 434],⟨areaIndex (0,8,9),true,(38129/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[392, 42, 422, 33, 428, 418, 10],⟨areaIndex (2,8,9),true,(17659/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[3, 400, 0, 413, 421, 10],⟨areaIndex (3,5,8),true,(137183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,9, false⟩,[3, 402, 405, 17, 437, 6],⟨areaIndex (0,7,9),true,(75323/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(75323/500000)⟩, ⟨areaIndex (3,5,8),true,(137183/1000000)⟩, ⟨areaIndex (2,8,9),true,(17659/100000)⟩,
   ⟨areaIndex (0,8,9),true,(38129/250000)⟩, ⟨areaIndex (4,5,9),false,(159353/250000)⟩, ⟨areaIndex (2,5,9),false,(689287/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(84161/250000)⟩, ⟨areaIndex (0,5,9),true,(338513/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(75323/500000)⟩, ⟨areaIndex (0,8,9),true,(38129/250000)⟩, ⟨areaIndex (3,5,8),true,(137183/1000000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpppmpStage0
