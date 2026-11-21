module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_FH/rmpmpmpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmpmpmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((249829/1000000),(907/1000)), ((119863/1000000),(807987/1000000)), ((21133/200000),(645551/1000000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(595037/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,8) false, Bracket.fact (1,4,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (422535856427/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (4,5,9) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨8,3,4,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨9,0,2,4,5⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨9,0,4,5,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,4,5,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 2 1 4 5 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 7 0 1 4 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 7 1 4 5 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 5 0 1 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 5 0 2 4 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 7 8 0 4 5 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,1,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,2,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,2,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,4,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (2,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,5,7,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def terms25 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-1023/1000),[(1,3,5)]), ((-1023/1000),[(1,5,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((-1),[(5,7,8)]), ((-1),[(7,8,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,1,3) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,1,4) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,2,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,2,4) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,3,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,3,8) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,4,5) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,4,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (3,4,5) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (3,5,9) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (4,5,7) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨9,0,3,4,5⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 0 4 1 3 5 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 0 4 2 3 5 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 1 8 2 4 5 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 3 5 0 4 8 9

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 3 5 4 7 8 9

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 4 7 1 2 5 9

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 4 9 0 3 5 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 4 9 0 3 5 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 7 8 1 3 5 9

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 8 9 0 1 3 7

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 8 9 0 2 3 7

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (0,1,3,7)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (0,3,4,8)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (1,3,4,7)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (1,3,7,8)

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (4,7,8,9)

def clause70 : Clause := [(relation70.index facts true).getD []]

def terms71 : SignedPoly := [((-1),[(4,8,9),(2,4,9)]), ((-1023/1000),[(4,8,9)]), ((1023/1000),[(2,4,8)])]

def clause71 : Clause := [(terms71.index facts).getD []]

theorem clause71_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause71).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms71 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 8) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms71,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms72 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause72 : Clause := [(terms72.index facts).getD []]

theorem clause72_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause72).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms72 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms72,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation73 : Relation := .fan (0,3,4) 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (0,4,7) 8

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .fan (1,3,4) 7

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (2,3,4) 7

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .plucker ⟨5,1,2,4,9⟩

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 0 4 3 5 8 9

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 3 7 0 4 5 9

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 4 7 0 1 2 9

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .six 5 8 0 1 3 4

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .six 5 8 0 2 3 4

def clause86 : Clause := [(relation86.index facts false).getD []]

def terms87 : SignedPoly := [((-1),[(0,1,3),(0,3,9)]), ((-1023/1000),[(0,1,3)]), ((1023/1000),[(0,1,9)])]

def clause87 : Clause := [(terms87.index facts).getD []]

theorem clause87_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause87).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms87 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms87,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation88 : Relation := .fan (1,3,5) 7

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .fan (1,4,5) 8

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .fan (2,3,5) 7

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨0,1,3,5,8⟩

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .plucker ⟨9,1,2,5,7⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .six 1 7 0 4 5 9

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .six 7 9 3 4 5 8

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .affine (1,3,5,7)

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .affine (2,3,4,7)

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .fan (3,8,9) 7

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .plucker ⟨7,0,4,8,9⟩

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .plucker ⟨7,3,4,8,9⟩

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .plucker ⟨7,4,5,8,9⟩

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .plucker ⟨8,0,1,3,5⟩

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .plucker ⟨8,0,4,5,7⟩

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .six 0 4 5 7 8 9

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .six 0 5 3 7 8 9

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .six 0 7 3 5 8 9

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .six 3 5 1 7 8 9

def clause107 : Clause := [(relation107.index facts true).getD []]

def terms108 : SignedPoly := [((1),[(1,3,8),(0,1,3)]), ((-1023/1000),[(1,3,8)]), ((1023/1000),[(0,3,8)])]

def clause108 : Clause := [(terms108.index facts).getD []]

theorem clause108_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause108).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms108 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 8) (c := 5) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms108,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   clause25_holds S hbox hs,
   clause26_holds S hbox hs,
   clause27_holds S hbox hs,
   clause28_holds S hbox hs,
   clause29_holds S hbox hs,
   clause30_holds S hbox hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   clause71_holds S hs,
   clause72_holds S hs,
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   clause87_holds S hs,
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   clause108_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 13, 7],⟨areaIndex (4,8,9),false,(10298/15625)⟩⟩, .regular ⟨.polynomial 0,[1, 14, 10],⟨areaIndex (5,8,9),false,(29567/62500)⟩⟩,
   .regular ⟨.polynomial 1,[58, 47, 56, 52, 7],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 2,[50, 12, 49, 15, 6],⟨areaIndex (4,5,8),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 3,[33, 0, 30, 22, 5],⟨areaIndex (2,5,8),true,(29413/250000)⟩⟩, .regular ⟨.polynomial 4,[23, 17, 22, 1, 6],⟨areaIndex (5,8,9),true,(19953/125000)⟩⟩,
   .regular ⟨.polynomial 5,[24, 15, 20, 2, 4],⟨areaIndex (3,4,8),true,(57741/500000)⟩⟩, .regular ⟨.polynomial 6,[4, 30, 52, 45, 9],⟨areaIndex (0,2,9),true,(1628/15625)⟩⟩,
   .regular ⟨.polynomial 7,[0, 20, 50, 31, 11],⟨areaIndex (2,5,9),true,(111637/1000000)⟩⟩, .regular ⟨.polynomial 8,[54, 3, 51, 18, 9],⟨areaIndex (0,8,9),true,(2528/15625)⟩⟩,
   .regular ⟨.polynomial 9,[55, 16, 0, 20, 9],⟨areaIndex (0,7,9),true,(60379/500000)⟩⟩, .regular ⟨.polynomial 10,[23, 17, 21, 5, 10],⟨areaIndex (5,7,9),true,(30113/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(30113/250000)⟩, ⟨areaIndex (0,7,9),true,(60379/500000)⟩, ⟨areaIndex (0,8,9),true,(2528/15625)⟩,
   ⟨areaIndex (2,5,9),true,(111637/1000000)⟩, ⟨areaIndex (0,2,9),true,(1628/15625)⟩, ⟨areaIndex (3,4,8),true,(57741/500000)⟩,
   ⟨areaIndex (5,8,9),true,(19953/125000)⟩, ⟨areaIndex (2,5,8),true,(29413/250000)⟩, ⟨areaIndex (4,5,8),true,(25703/250000)⟩,
   ⟨areaIndex (0,1,9),true,(25661/250000)⟩, ⟨areaIndex (5,8,9),false,(29567/62500)⟩, ⟨areaIndex (4,8,9),false,(10298/15625)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[45, 4, 24, 68, 42, 63, 17],⟨areaIndex (1,5,9),true,(67809/500000)⟩⟩, .regular ⟨.polynomial 12,[67, 35, 58, 53, 10, 38, 15],⟨areaIndex (0,2,7),true,(111857/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[47, 36, 26, 54, 1, 39, 16],⟨areaIndex (2,5,7),true,(57643/500000)⟩⟩, .regular ⟨.polynomial 14,[69, 33, 46, 64, 61, 51, 16],⟨areaIndex (0,1,8),true,(125473/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[68, 34, 40, 65, 62, 45, 17],⟨areaIndex (0,2,8),true,(125473/1000000)⟩⟩, .regular ⟨.polynomial 16,[64, 23, 59, 28, 62, 25, 17],⟨areaIndex (0,7,8),true,(96843/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 64, 49],⟨areaIndex (0,1,4),true,(311473/1000000)⟩⟩, .regular ⟨.polynomial 18,[5, 67, 47],⟨areaIndex (0,2,3),true,(297857/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[3, 66, 44],⟨areaIndex (0,2,4),true,(311473/1000000)⟩⟩, .regular ⟨.polynomial 20,[69, 10, 36],⟨areaIndex (0,3,9),true,(153379/500000)⟩⟩,
   .regular ⟨.polynomial 21,[68, 4, 33],⟨areaIndex (0,4,7),true,(282843/1000000)⟩⟩, .regular ⟨.polynomial 22,[47, 18, 19],⟨areaIndex (2,4,5),true,(39183/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(39183/125000)⟩, ⟨areaIndex (0,4,7),true,(282843/1000000)⟩, ⟨areaIndex (0,3,9),true,(153379/500000)⟩,
   ⟨areaIndex (0,2,4),true,(311473/1000000)⟩, ⟨areaIndex (0,2,3),true,(297857/1000000)⟩, ⟨areaIndex (0,1,4),true,(311473/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(96843/1000000)⟩, ⟨areaIndex (0,2,8),true,(125473/1000000)⟩, ⟨areaIndex (0,1,8),true,(125473/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(57643/500000)⟩, ⟨areaIndex (0,2,7),true,(111857/1000000)⟩, ⟨areaIndex (1,5,9),true,(67809/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[17, 42, 20],⟨areaIndex (3,4,5),true,(155647/500000)⟩⟩, .regular ⟨.polynomial 24,[44, 40, 13],⟨areaIndex (3,5,9),true,(76613/250000)⟩⟩,
   .regular ⟨.polynomial 25,[81],⟨areaIndex (0,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 26,[64],⟨areaIndex (0,1,4),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 26,[9],⟨areaIndex (1,3,4),false,(688527/1000000)⟩⟩, .regular ⟨.polynomial 27,[52],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 28,[42],⟨areaIndex (2,5,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 29,[43],⟨areaIndex (3,4,9),false,(186137/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[52],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 30,[8],⟨areaIndex (3,5,9),false,(568843/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[8],⟨areaIndex (3,4,5),false,(114737/200000)⟩⟩, .support 31 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [71, 1] ⟨areaIndex (1,5,9),true,(92333/500000)⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(92333/500000)⟩, ⟨areaIndex (3,4,5),false,(114737/200000)⟩, ⟨areaIndex (3,5,9),false,(568843/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,4,9),false,(186137/1000000)⟩, ⟨areaIndex (2,5,9),false,(153/500)⟩,
   ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (1,3,4),false,(688527/1000000)⟩, ⟨areaIndex (0,1,4),false,(721/1000)⟩,
   ⟨areaIndex (0,3,4),false,(721/1000)⟩, ⟨areaIndex (3,5,9),true,(76613/250000)⟩, ⟨areaIndex (3,4,5),true,(155647/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 32,[11],⟨areaIndex (2,3,5),false,(344353/500000)⟩⟩, .regular ⟨.polynomial 33,[13],⟨areaIndex (2,3,4),false,(85817/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[10, 69, 84, 22, 24, 78, 63],⟨areaIndex (2,7,8),true,(11929/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[43, 54, 28, 87, 82, 57, 33],⟨areaIndex (5,7,8),true,(100871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 61, 72, 75, 78, 67, 63],⟨areaIndex (2,7,9),true,(118123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[3, 62, 66, 69, 80, 75, 72],⟨areaIndex (1,7,8),true,(29549/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[5, 61, 27, 70, 12, 7],⟨areaIndex (4,5,7),false,(29949/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[8, 39, 61, 36, 98, 24, 96],⟨areaIndex (0,1,8),true,(647/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[9, 40, 62, 37, 24, 23, 95],⟨areaIndex (0,2,8),true,(165129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[10, 41, 63, 38, 93, 22, 89],⟨areaIndex (0,7,8),true,(4951/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[11, 42, 64, 39, 24, 91, 88],⟨areaIndex (0,8,9),true,(3574/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[12, 43, 65, 40, 76, 23],⟨areaIndex (2,5,8),true,(62681/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(62681/500000)⟩, ⟨areaIndex (0,8,9),true,(3574/15625)⟩, ⟨areaIndex (0,7,8),true,(4951/40000)⟩,
   ⟨areaIndex (0,2,8),true,(165129/1000000)⟩, ⟨areaIndex (0,1,8),true,(647/4000)⟩, ⟨areaIndex (4,5,7),false,(29949/50000)⟩,
   ⟨areaIndex (1,7,8),true,(29549/250000)⟩, ⟨areaIndex (2,7,9),true,(118123/1000000)⟩, ⟨areaIndex (5,7,8),true,(100871/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(11929/125000)⟩, ⟨areaIndex (2,3,4),false,(85817/125000)⟩, ⟨areaIndex (2,3,5),false,(344353/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[13, 44, 66, 41, 16, 14],⟨areaIndex (3,8,9),false,(404859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[14, 45, 67, 42, 69, 16],⟨areaIndex (4,8,9),false,(501803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[15, 46, 68, 43, 24, 62],⟨areaIndex (5,8,9),true,(2616/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,1, false⟩,[2, 57, 66, 67, 106, 7, 48],⟨areaIndex (0,1,7),true,(156731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[3, 58, 67, 68, 32, 7, 44],⟨areaIndex (0,2,7),true,(40669/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[10, 13, 64, 49, 76, 44, 12],⟨areaIndex (2,8,9),true,(70467/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, false⟩,[21, 3, 63, 50, 24, 23],⟨areaIndex (2,5,8),false,(411237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, false⟩,[22, 4, 64, 51, 30, 75],⟨areaIndex (3,4,8),true,(24497/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[23, 5, 65, 52, 23],⟨areaIndex (5,8,9),false,(16213/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[7, 63, 67, 68, 69, 6],⟨areaIndex (5,7,9),true,(159649/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[12, 64],⟨areaIndex (0,4,9),true,(5789/8000)⟩⟩, .regular ⟨.polynomial 35,[19, 65],⟨areaIndex (4,5,9),true,(700721/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(700721/1000000)⟩, ⟨areaIndex (0,4,9),true,(5789/8000)⟩, ⟨areaIndex (5,7,9),true,(159649/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(16213/40000)⟩, ⟨areaIndex (3,4,8),true,(24497/200000)⟩, ⟨areaIndex (2,5,8),false,(411237/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(70467/500000)⟩, ⟨areaIndex (0,2,7),true,(40669/250000)⟩, ⟨areaIndex (0,1,7),true,(156731/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(2616/15625)⟩, ⟨areaIndex (4,8,9),false,(501803/1000000)⟩, ⟨areaIndex (3,8,9),false,(404859/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[8, 108, 95],⟨areaIndex (0,1,3),true,(342731/1000000)⟩⟩, .regular ⟨.polynomial 37,[17, 107, 92],⟨areaIndex (0,1,4),true,(1391/4000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 110, 90],⟨areaIndex (0,2,3),true,(87169/250000)⟩⟩, .regular ⟨.polynomial 39,[18, 109, 87],⟨areaIndex (0,2,4),true,(351129/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[99, 22, 80],⟨areaIndex (1,3,8),true,(76049/250000)⟩⟩, .regular ⟨.polynomial 41,[93, 26, 81],⟨areaIndex (2,3,8),true,(35179/125000)⟩⟩,
   .regular ⟨.polynomial 42,[90, 18, 62],⟨areaIndex (2,4,5),true,(160587/500000)⟩⟩, .regular ⟨.polynomial 43,[92, 26, 77],⟨areaIndex (2,4,9),true,(304123/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[12, 86, 64],⟨areaIndex (3,4,5),true,(318297/1000000)⟩⟩, .regular ⟨.polynomial 45,[88, 84, 11],⟨areaIndex (3,5,9),true,(345649/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[66, 81, 30],⟨areaIndex (4,5,7),true,(296683/1000000)⟩⟩, .regular ⟨.polynomial 1,[127, 12, 9, 63, 76],⟨areaIndex (0,1,9),true,(117437/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(117437/1000000)⟩, ⟨areaIndex (4,5,7),true,(296683/1000000)⟩, ⟨areaIndex (3,5,9),true,(345649/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(318297/1000000)⟩, ⟨areaIndex (2,4,9),true,(304123/1000000)⟩, ⟨areaIndex (2,4,5),true,(160587/500000)⟩,
   ⟨areaIndex (2,3,8),true,(35179/125000)⟩, ⟨areaIndex (1,3,8),true,(76049/250000)⟩, ⟨areaIndex (0,2,4),true,(351129/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(87169/250000)⟩, ⟨areaIndex (0,1,4),true,(1391/4000)⟩, ⟨areaIndex (0,1,3),true,(342731/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[125, 13, 0, 119, 44],⟨areaIndex (0,5,9),true,(54243/500000)⟩⟩, .regular ⟨.polynomial 48,[114, 100, 111, 102, 42],⟨areaIndex (1,2,3),true,(30937/200000)⟩⟩,
   .regular ⟨.polynomial 49,[115, 6, 112, 7, 43],⟨areaIndex (1,2,4),true,(190041/1000000)⟩⟩, .regular ⟨.polynomial 50,[78, 45, 122, 7, 15],⟨areaIndex (0,2,4),false,(173049/200000)⟩⟩,
   .regular ⟨.polynomial 2,[123, 85, 122, 16, 79],⟨areaIndex (4,5,8),true,(51761/500000)⟩⟩, .regular ⟨.polynomial 51,[128, 95, 120, 106, 22],⟨areaIndex (0,3,5),true,(1151/10000)⟩⟩,
   .regular ⟨.polynomial 4,[96, 18, 8, 1, 43],⟨areaIndex (5,8,9),true,(87983/500000)⟩⟩, .regular ⟨.polynomial 5,[97, 88, 93, 2, 22],⟨areaIndex (3,4,8),true,(135273/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 12, 21, 118, 82],⟨areaIndex (0,2,9),true,(115187/1000000)⟩⟩, .regular ⟨.polynomial 52,[84, 47, 8, 101, 21],⟨areaIndex (0,3,9),false,(140019/200000)⟩⟩,
   .regular ⟨.polynomial 9,[23, 88, 35, 92, 32],⟨areaIndex (0,7,9),true,(88251/500000)⟩⟩, .regular ⟨.polynomial 53,[121, 13, 47, 110, 52],⟨areaIndex (1,3,9),true,(80587/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(80587/500000)⟩, ⟨areaIndex (0,7,9),true,(88251/500000)⟩, ⟨areaIndex (0,3,9),false,(140019/200000)⟩,
   ⟨areaIndex (0,2,9),true,(115187/1000000)⟩, ⟨areaIndex (3,4,8),true,(135273/1000000)⟩, ⟨areaIndex (5,8,9),true,(87983/500000)⟩,
   ⟨areaIndex (0,3,5),true,(1151/10000)⟩, ⟨areaIndex (4,5,8),true,(51761/500000)⟩, ⟨areaIndex (0,2,4),false,(173049/200000)⟩,
   ⟨areaIndex (1,2,4),true,(190041/1000000)⟩, ⟨areaIndex (1,2,3),true,(30937/200000)⟩, ⟨areaIndex (0,5,9),true,(54243/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 54,[122, 24, 48, 16, 53],⟨areaIndex (1,4,9),true,(396497/1000000)⟩⟩, .regular ⟨.polynomial 54,[123, 25, 49, 17, 87],⟨areaIndex (2,5,9),true,(135667/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[26, 92, 96, 7, 36],⟨areaIndex (5,7,9),true,(162477/1000000)⟩⟩, .regular ⟨.polynomial 55,[123, 133, 105, 25, 22, 134, 60],⟨areaIndex (1,5,8),true,(137747/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[117, 134, 106, 24, 22, 135, 61],⟨areaIndex (2,5,8),true,(67623/500000)⟩⟩, .regular ⟨.polynomial 57,[29, 128, 3, 120, 21, 1, 59],⟨areaIndex (1,8,9),true,(82993/500000)⟩⟩,
   .regular ⟨.polynomial 58,[136, 20, 99, 12, 31, 108, 55],⟨areaIndex (0,8,9),true,(57329/250000)⟩⟩, .regular ⟨.polynomial 59,[97, 22, 100, 110, 101, 109, 57],⟨areaIndex (4,7,8),true,(14107/125000)⟩⟩,
   .regular ⟨.polynomial 60,[133, 102, 56, 117, 130, 21, 61],⟨areaIndex (1,4,7),true,(174557/1000000)⟩⟩, .regular ⟨.polynomial 61,[15, 103, 137, 113, 141, 33, 96],⟨areaIndex (3,5,7),true,(9603/100000)⟩⟩,
   .regular ⟨.polynomial 62,[16, 103, 112, 35, 137, 114, 61],⟨areaIndex (0,3,8),true,(137281/1000000)⟩⟩, .regular ⟨.polynomial 63,[131, 101, 59, 111, 11, 55, 61],⟨areaIndex (1,7,8),true,(126777/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(126777/1000000)⟩, ⟨areaIndex (0,3,8),true,(137281/1000000)⟩, ⟨areaIndex (3,5,7),true,(9603/100000)⟩,
   ⟨areaIndex (1,4,7),true,(174557/1000000)⟩, ⟨areaIndex (4,7,8),true,(14107/125000)⟩, ⟨areaIndex (0,8,9),true,(57329/250000)⟩,
   ⟨areaIndex (1,8,9),true,(82993/500000)⟩, ⟨areaIndex (2,5,8),true,(67623/500000)⟩, ⟨areaIndex (1,5,8),true,(137747/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(162477/1000000)⟩, ⟨areaIndex (2,5,9),true,(135667/1000000)⟩, ⟨areaIndex (1,4,9),true,(396497/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 64,[35, 102, 131, 5, 144, 6, 47],⟨areaIndex (0,1,7),true,(169533/1000000)⟩⟩, .regular ⟨.polynomial 65,[34, 103, 125, 6, 145, 43, 48],⟨areaIndex (0,2,7),true,(20643/125000)⟩⟩,
   .regular ⟨.polynomial 66,[1, 146, 133],⟨areaIndex (0,1,3),true,(355533/1000000)⟩⟩, .regular ⟨.polynomial 18,[1, 147, 127],⟨areaIndex (0,2,3),true,(43893/125000)⟩⟩,
   .regular ⟨.polynomial 67,[5, 146, 20],⟨areaIndex (0,3,4),true,(182777/500000)⟩⟩, .regular ⟨.polynomial 20,[149, 18, 116],⟨areaIndex (0,3,9),true,(181251/500000)⟩⟩,
   .regular ⟨.polynomial 21,[148, 56, 10],⟨areaIndex (0,4,7),true,(329631/1000000)⟩⟩, .regular ⟨.polynomial 68,[138, 10, 124],⟨areaIndex (1,3,4),true,(360557/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[139, 8, 120],⟨areaIndex (1,3,8),true,(312777/1000000)⟩⟩, .regular ⟨.polynomial 22,[129, 16, 28],⟨areaIndex (2,4,5),true,(41471/125000)⟩⟩,
   .regular ⟨.polynomial 23,[26, 124, 29],⟨areaIndex (3,4,5),true,(66359/200000)⟩⟩, .regular ⟨.polynomial 24,[13, 122, 20],⟨areaIndex (3,5,9),true,(351507/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(351507/1000000)⟩, ⟨areaIndex (3,4,5),true,(66359/200000)⟩, ⟨areaIndex (2,4,5),true,(41471/125000)⟩,
   ⟨areaIndex (1,3,8),true,(312777/1000000)⟩, ⟨areaIndex (1,3,4),true,(360557/1000000)⟩, ⟨areaIndex (0,4,7),true,(329631/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(181251/500000)⟩, ⟨areaIndex (0,3,4),true,(182777/500000)⟩, ⟨areaIndex (0,2,3),true,(43893/125000)⟩,
   ⟨areaIndex (0,1,3),true,(355533/1000000)⟩, ⟨areaIndex (0,2,7),true,(20643/125000)⟩, ⟨areaIndex (0,1,7),true,(169533/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 70,[16, 118, 114],⟨areaIndex (4,8,9),true,(37357/125000)⟩⟩, .regular ⟨.polynomial 25,[8],⟨areaIndex (0,1,3),false,(317223/500000)⟩⟩,
   .regular ⟨.polynomial 25,[11],⟨areaIndex (0,3,4),false,(644467/1000000)⟩⟩, .regular ⟨.polynomial 26,[7],⟨areaIndex (0,1,4),false,(639443/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[50],⟨areaIndex (1,3,4),false,(2609/4000)⟩⟩, .regular ⟨.polynomial 27,[7],⟨areaIndex (2,4,9),false,(83529/125000)⟩⟩,
   .regular ⟨.polynomial 27,[46],⟨areaIndex (2,4,5),false,(695877/1000000)⟩⟩, .regular ⟨.polynomial 28,[55],⟨areaIndex (2,5,9),false,(299279/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[56],⟨areaIndex (3,4,9),false,(22427/125000)⟩⟩, .regular ⟨.polynomial 30,[10],⟨areaIndex (3,5,9),false,(274171/500000)⟩⟩,
   .regular ⟨.polynomial 30,[10],⟨areaIndex (3,4,5),false,(52863/100000)⟩⟩, .support 31 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [155, 1] ⟨areaIndex (1,5,9),true,(96501/500000)⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(96501/500000)⟩, ⟨areaIndex (3,4,5),false,(52863/100000)⟩, ⟨areaIndex (3,5,9),false,(274171/500000)⟩,
   ⟨areaIndex (3,4,9),false,(22427/125000)⟩, ⟨areaIndex (2,5,9),false,(299279/1000000)⟩, ⟨areaIndex (2,4,5),false,(695877/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(83529/125000)⟩, ⟨areaIndex (1,3,4),false,(2609/4000)⟩, ⟨areaIndex (0,1,4),false,(639443/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(644467/1000000)⟩, ⟨areaIndex (0,1,3),false,(317223/500000)⟩, ⟨areaIndex (4,8,9),true,(37357/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.support 71 ⟨areaIndex (4,8,9), areaIndex (2,4,9), areaIndex (2,4,8), (1023/1000)⟩ [11, 6] ⟨areaIndex (2,4,8),true,(2591/25000)⟩, .regular ⟨.polynomial 72,[47],⟨areaIndex (1,2,5),true,(30937/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[12, 157, 170, 25, 60, 9],⟨areaIndex (1,4,7),false,(51257/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[13, 158, 171, 26, 22, 19],⟨areaIndex (3,4,7),true,(26609/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[42, 139, 41, 172, 167, 142, 45],⟨areaIndex (5,7,8),true,(104021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,4,5, false⟩,[128, 16, 34, 171, 172, 65],⟨areaIndex (4,5,8),true,(5281/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[13, 2, 33, 161, 179, 48, 173],⟨areaIndex (0,5,7),true,(49457/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[14, 3, 34, 162, 165, 154, 59],⟨areaIndex (2,7,9),true,(61551/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[9, 2, 146, 48, 29, 66, 181],⟨areaIndex (0,1,8),true,(190271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[10, 3, 147, 49, 29, 65, 180],⟨areaIndex (0,2,8),true,(47497/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[11, 4, 148, 50, 178, 27, 3],⟨areaIndex (0,7,8),true,(136143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[12, 5, 149, 51, 29, 72, 58],⟨areaIndex (0,8,9),true,(267457/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(267457/1000000)⟩, ⟨areaIndex (0,7,8),true,(136143/1000000)⟩, ⟨areaIndex (0,2,8),true,(47497/250000)⟩,
   ⟨areaIndex (0,1,8),true,(190271/1000000)⟩, ⟨areaIndex (2,7,9),true,(61551/500000)⟩, ⟨areaIndex (0,5,7),true,(49457/500000)⟩,
   ⟨areaIndex (4,5,8),true,(5281/50000)⟩, ⟨areaIndex (5,7,8),true,(104021/1000000)⟩, ⟨areaIndex (3,4,7),true,(26609/250000)⟩,
   ⟨areaIndex (1,4,7),false,(51257/125000)⟩, ⟨areaIndex (1,2,5),true,(30937/200000)⟩, ⟨areaIndex (2,4,8),true,(2591/25000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[13, 6, 150, 52, 58, 57, 10],⟨areaIndex (1,2,8),true,(32181/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[14, 7, 151, 53, 49, 48, 13],⟨areaIndex (1,8,9),true,(105359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[15, 8, 152, 54, 163, 28],⟨areaIndex (2,5,8),true,(35369/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,4, true⟩,[16, 9, 153, 55, 16],⟨areaIndex (3,4,8),false,(33001/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[17, 10, 154, 56, 19, 18],⟨areaIndex (3,8,9),false,(9347/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[18, 11, 155, 57, 157, 104],⟨areaIndex (4,8,9),false,(59101/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[19, 12, 156, 58, 30, 78],⟨areaIndex (5,8,9),true,(96753/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,1, false⟩,[2, 145, 154, 155, 40, 10, 67],⟨areaIndex (0,1,7),true,(97389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[3, 146, 155, 156, 40, 10, 59],⟨areaIndex (0,2,7),true,(38497/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,8, true⟩,[4, 147, 156, 157, 36, 7],⟨areaIndex (1,7,8),true,(26043/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,4, true⟩,[5, 148, 157, 158, 6, 25],⟨areaIndex (3,4,7),false,(6577/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, false⟩,[110, 4, 34, 17, 28, 27],⟨areaIndex (2,5,8),false,(189227/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(189227/500000)⟩, ⟨areaIndex (3,4,7),false,(6577/31250)⟩, ⟨areaIndex (1,7,8),true,(26043/200000)⟩,
   ⟨areaIndex (0,2,7),true,(38497/200000)⟩, ⟨areaIndex (0,1,7),true,(97389/500000)⟩, ⟨areaIndex (5,8,9),true,(96753/500000)⟩,
   ⟨areaIndex (4,8,9),false,(59101/125000)⟩, ⟨areaIndex (3,8,9),false,(9347/25000)⟩, ⟨areaIndex (3,4,8),false,(33001/100000)⟩,
   ⟨areaIndex (2,5,8),true,(35369/250000)⟩, ⟨areaIndex (1,8,9),true,(105359/500000)⟩, ⟨areaIndex (1,2,8),true,(32181/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,3,4, false⟩,[111, 5, 35, 18, 37, 164],⟨areaIndex (3,4,8),true,(138453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[112, 6, 36, 19, 112],⟨areaIndex (5,8,9),false,(382661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[8, 152, 156, 54, 86, 7],⟨areaIndex (5,7,9),true,(175891/1000000)⟩⟩, .regular ⟨.polynomial 34,[16, 153],⟨areaIndex (0,4,9),true,(735993/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[23, 154],⟨areaIndex (4,5,9),true,(703871/1000000)⟩⟩, .regular ⟨.polynomial 36,[9, 197, 184],⟨areaIndex (0,1,3),true,(190389/500000)⟩⟩,
   .regular ⟨.polynomial 37,[21, 196, 181],⟨areaIndex (0,1,4),true,(376271/1000000)⟩⟩, .regular ⟨.polynomial 38,[10, 199, 179],⟨areaIndex (0,2,3),true,(75697/200000)⟩⟩,
   .regular ⟨.polynomial 39,[22, 198, 31],⟨areaIndex (0,2,4),true,(96657/250000)⟩⟩, .regular ⟨.polynomial 73,[58, 199, 8],⟨areaIndex (0,3,4),true,(184367/500000)⟩⟩,
   .regular ⟨.polynomial 74,[200, 23, 62],⟨areaIndex (0,4,7),true,(341999/1000000)⟩⟩, .regular ⟨.polynomial 75,[190, 62, 31],⟨areaIndex (1,3,4),true,(373993/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(373993/1000000)⟩, ⟨areaIndex (0,4,7),true,(341999/1000000)⟩, ⟨areaIndex (0,3,4),true,(184367/500000)⟩,
   ⟨areaIndex (0,2,4),true,(96657/250000)⟩, ⟨areaIndex (0,2,3),true,(75697/200000)⟩, ⟨areaIndex (0,1,4),true,(376271/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(190389/500000)⟩, ⟨areaIndex (4,5,9),true,(703871/1000000)⟩, ⟨areaIndex (0,4,9),true,(735993/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(175891/1000000)⟩, ⟨areaIndex (5,8,9),false,(382661/1000000)⟩, ⟨areaIndex (3,4,8),true,(138453/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 40,[191, 14, 172],⟨areaIndex (1,3,8),true,(63243/200000)⟩⟩, .regular ⟨.polynomial 76,[185, 182, 33],⟨areaIndex (2,3,4),true,(73109/250000)⟩⟩,
   .regular ⟨.polynomial 42,[37, 23, 32],⟨areaIndex (2,4,5),true,(21921/62500)⟩⟩, .regular ⟨.polynomial 43,[184, 31, 169],⟨areaIndex (2,4,9),true,(154551/500000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 178, 34],⟨areaIndex (3,4,5),true,(337073/1000000)⟩⟩, .regular ⟨.polynomial 45,[67, 176, 14],⟨areaIndex (3,5,9),true,(364921/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[36, 70, 37],⟨areaIndex (4,5,7),true,(322497/1000000)⟩⟩, .regular ⟨.polynomial 1,[219, 15, 12, 82, 87],⟨areaIndex (0,1,9),true,(129199/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[217, 16, 0, 211, 52],⟨areaIndex (0,5,9),true,(15729/125000)⟩⟩, .regular ⟨.polynomial 48,[43, 192, 203, 194, 49],⟨areaIndex (1,2,3),true,(177327/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[44, 6, 204, 7, 50],⟨areaIndex (1,2,4),true,(16797/62500)⟩⟩, .regular ⟨.polynomial 77,[13, 202, 215, 11, 57],⟨areaIndex (3,4,7),true,(13609/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(13609/125000)⟩, ⟨areaIndex (1,2,4),true,(16797/62500)⟩, ⟨areaIndex (1,2,3),true,(177327/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(15729/125000)⟩, ⟨areaIndex (0,1,9),true,(129199/1000000)⟩, ⟨areaIndex (4,5,7),true,(322497/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(364921/1000000)⟩, ⟨areaIndex (3,4,5),true,(337073/1000000)⟩, ⟨areaIndex (2,4,9),true,(154551/500000)⟩,
   ⟨areaIndex (2,4,5),true,(21921/62500)⟩, ⟨areaIndex (2,3,4),true,(73109/250000)⟩, ⟨areaIndex (1,3,8),true,(63243/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 78,[17, 19, 215, 83, 171],⟨areaIndex (1,4,5),true,(34281/100000)⟩⟩, .regular ⟨.polynomial 50,[172, 54, 216, 9, 20],⟨areaIndex (0,2,4),false,(829301/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[217, 61, 216, 21, 173],⟨areaIndex (4,5,8),true,(105953/1000000)⟩⟩, .regular ⟨.polynomial 79,[4, 62, 202, 11, 173],⟨areaIndex (2,4,8),true,(60977/500000)⟩⟩,
   .regular ⟨.polynomial 51,[223, 190, 215, 201, 28],⟨areaIndex (0,3,5),true,(125071/1000000)⟩⟩, .regular ⟨.polynomial 80,[51, 24, 4, 87, 58],⟨areaIndex (1,5,9),true,(44659/200000)⟩⟩,
   .regular ⟨.polynomial 4,[192, 25, 12, 3, 55],⟨areaIndex (5,8,9),true,(19697/100000)⟩⟩, .regular ⟨.polynomial 81,[223, 82, 20, 210, 32],⟨areaIndex (0,1,7),true,(7133/31250)⟩⟩,
   .regular ⟨.polynomial 5,[194, 67, 190, 5, 30],⟨areaIndex (3,4,8),true,(149883/1000000)⟩⟩, .regular ⟨.polynomial 52,[180, 59, 12, 197, 28],⟨areaIndex (0,3,9),false,(133807/200000)⟩⟩,
   .regular ⟨.polynomial 9,[30, 184, 46, 188, 40],⟨areaIndex (0,7,9),true,(1579/8000)⟩⟩, .regular ⟨.polynomial 53,[217, 17, 5, 206, 63],⟨areaIndex (1,3,9),true,(91393/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(91393/500000)⟩, ⟨areaIndex (0,7,9),true,(1579/8000)⟩, ⟨areaIndex (0,3,9),false,(133807/200000)⟩,
   ⟨areaIndex (3,4,8),true,(149883/1000000)⟩, ⟨areaIndex (0,1,7),true,(7133/31250)⟩, ⟨areaIndex (5,8,9),true,(19697/100000)⟩,
   ⟨areaIndex (1,5,9),true,(44659/200000)⟩, ⟨areaIndex (0,3,5),true,(125071/1000000)⟩, ⟨areaIndex (2,4,8),true,(60977/500000)⟩,
   ⟨areaIndex (4,5,8),true,(105953/1000000)⟩, ⟨areaIndex (0,2,4),false,(829301/1000000)⟩, ⟨areaIndex (1,4,5),true,(34281/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 54,[218, 31, 6, 20, 182],⟨areaIndex (2,5,9),true,(75187/500000)⟩⟩, .regular ⟨.polynomial 10,[32, 187, 191, 6, 43],⟨areaIndex (5,7,9),true,(22149/125000)⟩⟩,
   .regular ⟨.polynomial 55,[218, 228, 200, 31, 25, 229, 71],⟨areaIndex (1,5,8),true,(31991/200000)⟩⟩, .regular ⟨.polynomial 82,[201, 35, 197, 230, 21, 229, 72],⟨areaIndex (5,8,9),true,(24891/125000)⟩⟩,
   .regular ⟨.polynomial 57,[35, 51, 3, 215, 24, 1, 69],⟨areaIndex (1,8,9),true,(2539/10000)⟩⟩, .regular ⟨.polynomial 59,[191, 24, 76, 91, 195, 203, 67],⟨areaIndex (4,7,8),true,(125279/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[233, 201, 37, 234, 21, 18, 189],⟨areaIndex (3,5,7),true,(49883/500000)⟩⟩, .regular ⟨.polynomial 84,[243, 197, 225, 32, 23, 212, 64],⟨areaIndex (0,2,9),true,(127959/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[66, 198, 14, 213, 226, 25, 65],⟨areaIndex (2,5,9),true,(79433/500000)⟩⟩, .regular ⟨.polynomial 60,[67, 199, 15, 214, 227, 26, 73],⟨areaIndex (1,4,7),true,(217671/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[17, 81, 208, 42, 233, 210, 157],⟨areaIndex (0,3,8),true,(145431/1000000)⟩⟩, .regular ⟨.polynomial 85,[41, 20, 35, 234, 40, 209, 80],⟨areaIndex (1,5,8),true,(42717/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(42717/250000)⟩, ⟨areaIndex (0,3,8),true,(145431/1000000)⟩, ⟨areaIndex (1,4,7),true,(217671/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(79433/500000)⟩, ⟨areaIndex (0,2,9),true,(127959/1000000)⟩, ⟨areaIndex (3,5,7),true,(49883/500000)⟩,
   ⟨areaIndex (4,7,8),true,(125279/1000000)⟩, ⟨areaIndex (1,8,9),true,(2539/10000)⟩, ⟨areaIndex (5,8,9),true,(24891/125000)⟩,
   ⟨areaIndex (1,5,8),true,(31991/200000)⟩, ⟨areaIndex (5,7,9),true,(22149/125000)⟩, ⟨areaIndex (2,5,9),true,(75187/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 86,[40, 21, 34, 235, 39, 210, 81],⟨areaIndex (2,5,8),true,(160217/1000000)⟩⟩, .regular ⟨.polynomial 63,[229, 199, 19, 209, 13, 68, 75],⟨areaIndex (1,7,8),true,(71547/500000)⟩⟩,
   .regular ⟨.polynomial 66,[18, 242, 229],⟨areaIndex (0,1,3),true,(25891/62500)⟩⟩, .regular ⟨.polynomial 67,[4, 241, 18],⟨areaIndex (0,3,4),true,(194157/500000)⟩⟩,
   .regular ⟨.polynomial 20,[244, 17, 211],⟨areaIndex (0,3,9),true,(3067/8000)⟩⟩, .regular ⟨.polynomial 21,[243, 66, 11],⟨areaIndex (0,4,7),true,(177211/500000)⟩⟩,
   .regular ⟨.polynomial 68,[233, 8, 30],⟨areaIndex (1,3,4),true,(419543/1000000)⟩⟩, .regular ⟨.polynomial 69,[234, 5, 215],⟨areaIndex (1,3,8),true,(164547/500000)⟩⟩,
   .regular ⟨.polynomial 22,[28, 7, 29],⟨areaIndex (2,4,5),true,(97031/250000)⟩⟩, .regular ⟨.polynomial 23,[24, 219, 30],⟨areaIndex (3,4,5),true,(87209/250000)⟩⟩,
   .regular ⟨.polynomial 24,[15, 217, 20],⟨areaIndex (3,5,9),true,(184979/500000)⟩⟩, .regular ⟨.polynomial 70,[17, 213, 209],⟨areaIndex (4,8,9),true,(311279/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(311279/1000000)⟩, ⟨areaIndex (3,5,9),true,(184979/500000)⟩, ⟨areaIndex (3,4,5),true,(87209/250000)⟩,
   ⟨areaIndex (2,4,5),true,(97031/250000)⟩, ⟨areaIndex (1,3,8),true,(164547/500000)⟩, ⟨areaIndex (1,3,4),true,(419543/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(177211/500000)⟩, ⟨areaIndex (0,3,9),true,(3067/8000)⟩, ⟨areaIndex (0,3,4),true,(194157/500000)⟩,
   ⟨areaIndex (0,1,3),true,(25891/62500)⟩, ⟨areaIndex (1,7,8),true,(71547/500000)⟩, ⟨areaIndex (2,5,8),true,(160217/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 25,[8],⟨areaIndex (0,1,3),false,(305843/500000)⟩⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (0,3,4),false,(36609/62500)⟩⟩,
   .regular ⟨.polynomial 26,[7],⟨areaIndex (0,1,4),false,(580457/1000000)⟩⟩, .regular ⟨.polynomial 26,[56],⟨areaIndex (1,3,4),false,(623729/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[7],⟨areaIndex (2,4,9),false,(152969/250000)⟩⟩, .regular ⟨.polynomial 27,[49],⟨areaIndex (2,4,5),false,(345449/500000)⟩⟩,
   .regular ⟨.polynomial 28,[61],⟨areaIndex (2,5,9),false,(296129/1000000)⟩⟩, .regular ⟨.polynomial 29,[62],⟨areaIndex (3,4,9),false,(88133/500000)⟩⟩,
   .regular ⟨.polynomial 30,[10],⟨areaIndex (3,5,9),false,(531301/1000000)⟩⟩, .regular ⟨.polynomial 30,[10],⟨areaIndex (3,4,5),false,(510179/1000000)⟩⟩,
   .support 87 ⟨areaIndex (0,1,3), areaIndex (0,3,9), areaIndex (0,1,9), (1023/1000)⟩ [19, 36] ⟨areaIndex (0,1,9),true,(28667/200000)⟩, .support 71 ⟨areaIndex (4,8,9), areaIndex (2,4,9), areaIndex (2,4,8), (1023/1000)⟩ [11, 6] ⟨areaIndex (2,4,8),true,(125097/1000000)⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(125097/1000000)⟩, ⟨areaIndex (0,1,9),true,(28667/200000)⟩, ⟨areaIndex (3,4,5),false,(510179/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(531301/1000000)⟩, ⟨areaIndex (3,4,9),false,(88133/500000)⟩, ⟨areaIndex (2,5,9),false,(296129/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(345449/500000)⟩, ⟨areaIndex (2,4,9),false,(152969/250000)⟩, ⟨areaIndex (1,3,4),false,(623729/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(580457/1000000)⟩, ⟨areaIndex (0,3,4),false,(36609/62500)⟩, ⟨areaIndex (0,1,3),false,(305843/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 72,[50],⟨areaIndex (1,2,5),true,(177327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[12, 252, 265, 41, 12],⟨areaIndex (0,1,7),false,(212843/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[13, 253, 266, 42, 67, 10],⟨areaIndex (1,4,7),false,(18843/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[14, 254, 267, 43, 23, 20],⟨areaIndex (3,4,7),true,(4913/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[15, 255, 268, 44, 55, 46, 7],⟨areaIndex (5,7,9),false,(39583/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[14, 252, 267, 92, 14],⟨areaIndex (0,1,8),false,(394457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[44, 237, 43, 270, 265, 240, 38],⟨areaIndex (5,7,8),true,(13469/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,4,5, false⟩,[226, 19, 91, 269, 270, 74],⟨areaIndex (4,5,8),true,(53633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[16, 4, 34, 259, 277, 51, 271],⟨areaIndex (0,5,7),true,(1628/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[17, 5, 35, 260, 263, 252, 65],⟨areaIndex (2,7,9),true,(125221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[12, 2, 244, 49, 31, 75, 279],⟨areaIndex (0,1,8),true,(212181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[13, 3, 245, 50, 275, 29, 2],⟨areaIndex (0,7,8),true,(71971/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(71971/500000)⟩, ⟨areaIndex (0,1,8),true,(212181/1000000)⟩, ⟨areaIndex (2,7,9),true,(125221/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(1628/15625)⟩, ⟨areaIndex (4,5,8),true,(53633/500000)⟩, ⟨areaIndex (5,7,8),true,(13469/125000)⟩,
   ⟨areaIndex (0,1,8),false,(394457/1000000)⟩, ⟨areaIndex (5,7,9),false,(39583/125000)⟩, ⟨areaIndex (3,4,7),true,(4913/40000)⟩,
   ⟨areaIndex (1,4,7),false,(18843/50000)⟩, ⟨areaIndex (0,1,7),false,(212843/500000)⟩, ⟨areaIndex (1,2,5),true,(177327/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[14, 4, 246, 51, 31, 80, 63],⟨areaIndex (0,8,9),true,(145603/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[15, 5, 247, 52, 63, 62, 12],⟨areaIndex (1,2,8),true,(24249/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,4, true⟩,[16, 6, 248, 53, 16],⟨areaIndex (3,4,8),false,(309913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[17, 7, 249, 54, 19, 18],⟨areaIndex (3,8,9),false,(88719/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[18, 8, 250, 55, 252, 199],⟨areaIndex (4,8,9),false,(458601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[19, 9, 251, 56, 30, 84],⟨areaIndex (5,8,9),true,(51523/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,1, false⟩,[2, 240, 249, 250, 39, 7, 19],⟨areaIndex (0,1,7),true,(1859/8000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,5, true⟩,[3, 241, 250, 251, 62, 278, 70],⟨areaIndex (0,5,7),true,(13751/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[4, 242, 251, 252, 272, 44, 62],⟨areaIndex (1,5,7),true,(124419/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,8, true⟩,[5, 243, 252, 253, 37, 52],⟨areaIndex (1,7,8),true,(152781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[6, 244, 253, 254, 267, 45, 49],⟨areaIndex (2,5,7),true,(56649/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,4, true⟩,[7, 245, 254, 255, 8, 27],⟨areaIndex (3,4,7),false,(193673/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(193673/1000000)⟩, ⟨areaIndex (2,5,7),true,(56649/250000)⟩, ⟨areaIndex (1,7,8),true,(152781/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(124419/500000)⟩, ⟨areaIndex (0,5,7),true,(13751/125000)⟩, ⟨areaIndex (0,1,7),true,(1859/8000)⟩,
   ⟨areaIndex (5,8,9),true,(51523/250000)⟩, ⟨areaIndex (4,8,9),false,(458601/1000000)⟩, ⟨areaIndex (3,8,9),false,(88719/250000)⟩,
   ⟨areaIndex (3,4,8),false,(309913/1000000)⟩, ⟨areaIndex (1,2,8),true,(24249/125000)⟩, ⟨areaIndex (0,8,9),true,(145603/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,3,4, false⟩,[207, 6, 36, 16, 38, 260],⟨areaIndex (3,4,8),true,(150623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[8, 247, 251, 55, 92, 7],⟨areaIndex (5,7,9),true,(184531/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 248],⟨areaIndex (0,4,9),true,(46487/62500)⟩⟩, .regular ⟨.polynomial 35,[20, 249],⟨areaIndex (4,5,9),true,(353801/500000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 292, 279],⟨areaIndex (0,1,3),true,(3347/8000)⟩⟩, .regular ⟨.polynomial 37,[18, 291, 276],⟨areaIndex (0,1,4),true,(398181/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[292, 18, 60],⟨areaIndex (0,4,7),true,(362221/1000000)⟩⟩, .regular ⟨.polynomial 75,[282, 57, 27],⟨areaIndex (1,3,4),true,(54187/125000)⟩⟩,
   .regular ⟨.polynomial 88,[283, 11, 61],⟨areaIndex (1,3,5),true,(110401/250000)⟩⟩, .regular ⟨.polynomial 40,[284, 11, 265],⟨areaIndex (1,3,8),true,(338781/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[281, 58, 26],⟨areaIndex (1,4,5),true,(185567/500000)⟩⟩, .regular ⟨.polynomial 90,[279, 12, 64],⟨areaIndex (2,3,5),true,(209681/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(209681/500000)⟩, ⟨areaIndex (1,4,5),true,(185567/500000)⟩, ⟨areaIndex (1,3,8),true,(338781/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(110401/250000)⟩, ⟨areaIndex (1,3,4),true,(54187/125000)⟩, ⟨areaIndex (0,4,7),true,(362221/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(398181/1000000)⟩, ⟨areaIndex (0,1,3),true,(3347/8000)⟩, ⟨areaIndex (4,5,9),true,(353801/500000)⟩,
   ⟨areaIndex (0,4,9),true,(46487/62500)⟩, ⟨areaIndex (5,7,9),true,(184531/1000000)⟩, ⟨areaIndex (3,4,8),true,(150623/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 42,[36, 59, 28],⟨areaIndex (2,4,5),true,(19629/50000)⟩⟩, .regular ⟨.polynomial 43,[278, 27, 263],⟨areaIndex (2,4,9),true,(311221/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[13, 272, 30],⟨areaIndex (3,4,5),true,(350889/1000000)⟩⟩, .regular ⟨.polynomial 45,[68, 270, 13],⟨areaIndex (3,5,9),true,(377297/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[32, 70, 33],⟨areaIndex (4,5,7),true,(340297/1000000)⟩⟩, .regular ⟨.polynomial 1,[313, 14, 11, 69, 87],⟨areaIndex (0,1,9),true,(144849/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[13, 301, 311, 67, 36],⟨areaIndex (0,3,5),true,(66463/500000)⟩⟩, .regular ⟨.polynomial 47,[312, 16, 1, 306, 52],⟨areaIndex (0,5,9),true,(17797/125000)⟩⟩,
   .regular ⟨.polynomial 48,[43, 287, 298, 8, 49],⟨areaIndex (1,2,3),true,(187391/1000000)⟩⟩, .regular ⟨.polynomial 49,[44, 7, 299, 8, 50],⟨areaIndex (1,2,4),true,(61931/200000)⟩⟩,
   .regular ⟨.polynomial 2,[309, 58, 308, 18, 265],⟨areaIndex (4,5,8),true,(5383/50000)⟩⟩, .regular ⟨.polynomial 80,[46, 19, 12, 74, 53],⟨areaIndex (1,5,9),true,(266953/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(266953/1000000)⟩, ⟨areaIndex (4,5,8),true,(5383/50000)⟩, ⟨areaIndex (1,2,4),true,(61931/200000)⟩,
   ⟨areaIndex (1,2,3),true,(187391/1000000)⟩, ⟨areaIndex (0,5,9),true,(17797/125000)⟩, ⟨areaIndex (0,3,5),true,(66463/500000)⟩,
   ⟨areaIndex (0,1,9),true,(144849/1000000)⟩, ⟨areaIndex (4,5,7),true,(340297/1000000)⟩, ⟨areaIndex (3,5,9),true,(377297/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(350889/1000000)⟩, ⟨areaIndex (2,4,9),true,(311221/1000000)⟩, ⟨areaIndex (2,4,5),true,(19629/50000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 4,[282, 20, 8, 1, 50],⟨areaIndex (5,8,9),true,(104303/500000)⟩⟩, .regular ⟨.polynomial 81,[313, 75, 18, 300, 25],⟨areaIndex (0,1,7),true,(139229/500000)⟩⟩,
   .regular ⟨.polynomial 81,[314, 76, 19, 301, 48],⟨areaIndex (3,4,7),true,(126689/1000000)⟩⟩, .regular ⟨.polynomial 52,[270, 54, 7, 287, 23],⟨areaIndex (0,3,9),false,(80267/125000)⟩⟩,
   .regular ⟨.polynomial 9,[25, 274, 39, 278, 35],⟨areaIndex (0,7,9),true,(209887/1000000)⟩⟩, .regular ⟨.polynomial 53,[307, 13, 5, 296, 58],⟨areaIndex (1,3,9),true,(25291/125000)⟩⟩,
   .regular ⟨.polynomial 54,[308, 26, 6, 16, 272],⟨areaIndex (2,5,9),true,(41621/250000)⟩⟩, .regular ⟨.polynomial 92,[309, 29, 7, 45, 60],⟨areaIndex (1,7,9),true,(42709/250000)⟩⟩,
   .regular ⟨.polynomial 10,[28, 278, 282, 7, 39],⟨areaIndex (5,7,9),true,(92899/500000)⟩⟩, .regular ⟨.polynomial 55,[24, 319, 291, 27, 23, 320, 67],⟨areaIndex (1,5,8),true,(187123/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[292, 31, 288, 321, 18, 320, 68],⟨areaIndex (5,8,9),true,(44459/200000)⟩⟩, .regular ⟨.polynomial 93,[322, 3, 31, 9, 15, 85, 278],⟨areaIndex (1,5,7),true,(138567/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(138567/500000)⟩, ⟨areaIndex (5,8,9),true,(44459/200000)⟩, ⟨areaIndex (1,5,8),true,(187123/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(92899/500000)⟩, ⟨areaIndex (1,7,9),true,(42709/250000)⟩, ⟨areaIndex (2,5,9),true,(41621/250000)⟩,
   ⟨areaIndex (1,3,9),true,(25291/125000)⟩, ⟨areaIndex (0,7,9),true,(209887/1000000)⟩, ⟨areaIndex (0,3,9),false,(80267/125000)⟩,
   ⟨areaIndex (3,4,7),true,(126689/1000000)⟩, ⟨areaIndex (0,1,7),true,(139229/500000)⟩, ⟨areaIndex (5,8,9),true,(104303/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 57,[32, 46, 5, 307, 22, 2, 66],⟨areaIndex (1,8,9),true,(305383/1000000)⟩⟩, .regular ⟨.polynomial 59,[283, 22, 73, 90, 287, 295, 64],⟨areaIndex (4,7,8),true,(2723/20000)⟩⟩,
   .regular ⟨.polynomial 83,[325, 293, 34, 326, 18, 11, 281],⟨areaIndex (3,5,7),true,(105089/1000000)⟩⟩, .regular ⟨.polynomial 60,[62, 289, 15, 304, 317, 22, 60],⟨areaIndex (2,5,9),true,(96807/500000)⟩⟩,
   .regular ⟨.polynomial 60,[63, 290, 16, 305, 318, 23, 69],⟨areaIndex (1,4,7),true,(123199/500000)⟩⟩, .regular ⟨.polynomial 62,[22, 77, 299, 38, 324, 301, 248],⟨areaIndex (0,3,8),true,(151433/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[37, 19, 34, 325, 36, 300, 76],⟨areaIndex (1,5,8),true,(13059/62500)⟩⟩, .regular ⟨.polynomial 63,[34, 289, 19, 299, 13, 60, 70],⟨areaIndex (1,7,8),true,(8253/50000)⟩⟩,
   .regular ⟨.polynomial 94,[29, 290, 21, 299, 302, 294, 63],⟨areaIndex (3,4,8),true,(80991/500000)⟩⟩, .regular ⟨.polynomial 66,[19, 333, 320],⟨areaIndex (0,1,3),true,(232229/500000)⟩⟩,
   .regular ⟨.polynomial 67,[4, 332, 1],⟨areaIndex (0,3,4),true,(81283/200000)⟩⟩, .regular ⟨.polynomial 20,[335, 18, 302],⟨areaIndex (0,3,9),true,(395887/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(395887/1000000)⟩, ⟨areaIndex (0,3,4),true,(81283/200000)⟩, ⟨areaIndex (0,1,3),true,(232229/500000)⟩,
   ⟨areaIndex (3,4,8),true,(80991/500000)⟩, ⟨areaIndex (1,7,8),true,(8253/50000)⟩, ⟨areaIndex (1,5,8),true,(13059/62500)⟩,
   ⟨areaIndex (0,3,8),true,(151433/1000000)⟩, ⟨areaIndex (1,4,7),true,(123199/500000)⟩, ⟨areaIndex (2,5,9),true,(96807/500000)⟩,
   ⟨areaIndex (3,5,7),true,(105089/1000000)⟩, ⟨areaIndex (4,7,8),true,(2723/20000)⟩, ⟨areaIndex (1,8,9),true,(305383/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 21,[334, 60, 10],⟨areaIndex (0,4,7),true,(93273/250000)⟩⟩, .regular ⟨.polynomial 68,[324, 8, 22],⟨areaIndex (1,3,4),true,(466087/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[325, 14, 11],⟨areaIndex (1,3,5),true,(475223/1000000)⟩⟩, .regular ⟨.polynomial 69,[326, 7, 307],⟨areaIndex (1,3,8),true,(17553/50000)⟩⟩,
   .regular ⟨.polynomial 96,[320, 317, 25],⟨areaIndex (2,3,4),true,(312689/1000000)⟩⟩, .regular ⟨.polynomial 23,[8, 311, 30],⟨areaIndex (3,4,5),true,(181321/500000)⟩⟩,
   .regular ⟨.polynomial 24,[15, 309, 21],⟨areaIndex (3,5,9),true,(383887/1000000)⟩⟩, .regular ⟨.polynomial 70,[17, 305, 301],⟨areaIndex (4,8,9),true,(6443/20000)⟩⟩,
   .regular ⟨.polynomial 25,[9],⟨areaIndex (0,1,3),false,(118717/200000)⟩⟩, .regular ⟨.polynomial 25,[11],⟨areaIndex (0,3,4),false,(267771/500000)⟩⟩,
   .regular ⟨.polynomial 26,[8],⟨areaIndex (0,1,4),false,(533913/1000000)⟩⟩, .regular ⟨.polynomial 26,[53],⟨areaIndex (1,3,4),false,(601819/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(601819/1000000)⟩, ⟨areaIndex (0,1,4),false,(533913/1000000)⟩, ⟨areaIndex (0,3,4),false,(267771/500000)⟩,
   ⟨areaIndex (0,1,3),false,(118717/200000)⟩, ⟨areaIndex (4,8,9),true,(6443/20000)⟩, ⟨areaIndex (3,5,9),true,(383887/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(181321/500000)⟩, ⟨areaIndex (2,3,4),true,(312689/1000000)⟩, ⟨areaIndex (1,3,8),true,(17553/50000)⟩,
   ⟨areaIndex (1,3,5),true,(475223/1000000)⟩, ⟨areaIndex (1,3,4),true,(466087/1000000)⟩, ⟨areaIndex (0,4,7),true,(93273/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 28,[56],⟨areaIndex (2,5,9),false,(146199/500000)⟩⟩, .regular ⟨.polynomial 29,[57],⟨areaIndex (3,4,9),false,(34507/200000)⟩⟩,
   .regular ⟨.polynomial 30,[8],⟨areaIndex (3,5,9),false,(103499/200000)⟩⟩, .regular ⟨.polynomial 30,[8],⟨areaIndex (3,4,5),false,(397/800)⟩⟩,
   .support 87 ⟨areaIndex (0,1,3), areaIndex (0,3,9), areaIndex (0,1,9), (1023/1000)⟩ [18, 36] ⟨areaIndex (0,1,9),true,(86459/500000)⟩, .regular ⟨.polynomial 72,[44],⟨areaIndex (1,2,5),true,(187391/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[13],⟨areaIndex (2,4,5),false,(687311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[10, 342, 355, 41, 10],⟨areaIndex (0,1,7),false,(81517/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[11, 343, 356, 42, 9, 10],⟨areaIndex (0,4,7),false,(451381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[12, 344, 357, 43, 22, 19],⟨areaIndex (3,4,7),true,(136699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,9, true⟩,[13, 345, 358, 44, 22, 40],⟨areaIndex (3,7,9),true,(3749/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[14, 346, 359, 45, 51, 47, 8],⟨areaIndex (5,7,9),false,(291207/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(291207/1000000)⟩, ⟨areaIndex (3,7,9),true,(3749/40000)⟩, ⟨areaIndex (3,4,7),true,(136699/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(451381/1000000)⟩, ⟨areaIndex (0,1,7),false,(81517/200000)⟩, ⟨areaIndex (2,4,5),false,(687311/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(187391/1000000)⟩, ⟨areaIndex (0,1,9),true,(86459/500000)⟩, ⟨areaIndex (3,4,5),false,(397/800)⟩,
   ⟨areaIndex (3,5,9),false,(103499/200000)⟩, ⟨areaIndex (3,4,9),false,(34507/200000)⟩, ⟨areaIndex (2,5,9),false,(146199/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[14, 27, 358, 30, 14],⟨areaIndex (3,4,8),false,(291109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[45, 2, 44, 361, 356, 331, 38],⟨areaIndex (5,7,8),true,(4469/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,1, true⟩,[5, 36, 86, 360, 15, 6],⟨areaIndex (0,1,8),false,(346841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,3, true⟩,[318, 19, 86, 361, 17, 27],⟨areaIndex (0,3,8),false,(120551/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,7, true⟩,[319, 20, 87, 362, 7, 47],⟨areaIndex (0,7,8),false,(216293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,4,5, false⟩,[320, 21, 88, 363, 364, 73],⟨areaIndex (4,5,8),true,(108809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[18, 8, 37, 353, 356, 345, 64],⟨areaIndex (2,7,9),true,(63361/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[15, 1, 337, 34, 33, 73, 372],⟨areaIndex (0,1,8),true,(231639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[16, 2, 338, 35, 368, 31, 84],⟨areaIndex (0,7,8),true,(75521/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[17, 3, 339, 36, 60, 59, 15],⟨areaIndex (1,2,8),true,(210303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[18, 4, 340, 37, 20, 19],⟨areaIndex (3,8,9),false,(339381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,5, true⟩,[0, 329, 12, 339, 64, 366, 63],⟨areaIndex (0,5,7),true,(117471/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(117471/1000000)⟩, ⟨areaIndex (3,8,9),false,(339381/1000000)⟩, ⟨areaIndex (1,2,8),true,(210303/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(75521/500000)⟩, ⟨areaIndex (0,1,8),true,(231639/1000000)⟩, ⟨areaIndex (2,7,9),true,(63361/500000)⟩,
   ⟨areaIndex (4,5,8),true,(108809/1000000)⟩, ⟨areaIndex (0,7,8),false,(216293/1000000)⟩, ⟨areaIndex (0,3,8),false,(120551/500000)⟩,
   ⟨areaIndex (0,1,8),false,(346841/1000000)⟩, ⟨areaIndex (5,7,8),true,(4469/40000)⟩, ⟨areaIndex (3,4,8),false,(291109/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[1, 330, 13, 340, 33, 41, 60],⟨areaIndex (1,5,7),true,(18613/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,8, true⟩,[2, 331, 14, 341, 33, 48],⟨areaIndex (1,7,8),true,(179883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,4, true⟩,[3, 332, 15, 342, 13, 24],⟨areaIndex (3,4,7),false,(35769/200000)⟩⟩, .regular ⟨.polynomial 34,[6, 333],⟨areaIndex (0,4,9),true,(187723/250000)⟩⟩,
   .regular ⟨.polynomial 35,[14, 334],⟨areaIndex (4,5,9),true,(28463/40000)⟩⟩, .regular ⟨.polynomial 74,[375, 8, 51],⟨areaIndex (0,4,7),true,(11881/31250)⟩⟩,
   .regular ⟨.polynomial 74,[21, 376, 9],⟨areaIndex (4,7,8),false,(207339/1000000)⟩⟩, .regular ⟨.polynomial 88,[366, 6, 52],⟨areaIndex (1,3,5),true,(495897/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[367, 6, 348],⟨areaIndex (1,3,8),true,(365883/1000000)⟩⟩, .regular ⟨.polynomial 89,[364, 50, 15],⟨areaIndex (1,4,5),true,(410753/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[359, 15, 344],⟨areaIndex (2,4,9),true,(156361/500000)⟩⟩, .regular ⟨.polynomial 44,[50, 353, 17],⟨areaIndex (3,4,5),true,(363791/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(363791/1000000)⟩, ⟨areaIndex (2,4,9),true,(156361/500000)⟩, ⟨areaIndex (1,4,5),true,(410753/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(365883/1000000)⟩, ⟨areaIndex (1,3,5),true,(495897/1000000)⟩, ⟨areaIndex (4,7,8),false,(207339/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(11881/31250)⟩, ⟨areaIndex (4,5,9),true,(28463/40000)⟩, ⟨areaIndex (0,4,9),true,(187723/250000)⟩,
   ⟨areaIndex (3,4,7),false,(35769/200000)⟩, ⟨areaIndex (1,7,8),true,(179883/1000000)⟩, ⟨areaIndex (1,5,7),true,(18613/62500)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 97,[352, 25, 342],⟨areaIndex (3,8,9),true,(11189/40000)⟩⟩, .regular ⟨.polynomial 46,[19, 59, 23],⟨areaIndex (4,5,7),true,(89171/250000)⟩⟩,
   .regular ⟨.polynomial 91,[52, 381, 391, 56, 23],⟨areaIndex (0,3,5),true,(165141/1000000)⟩⟩, .regular ⟨.polynomial 47,[392, 11, 34, 386, 40],⟨areaIndex (0,5,9),true,(80457/500000)⟩⟩,
   .regular ⟨.polynomial 80,[34, 11, 6, 60, 33],⟨areaIndex (1,5,9),true,(154857/500000)⟩⟩, .regular ⟨.polynomial 81,[389, 60, 11, 376, 14],⟨areaIndex (0,1,7),true,(81457/250000)⟩⟩,
   .regular ⟨.polynomial 81,[390, 61, 12, 377, 34],⟨areaIndex (3,4,7),true,(142971/1000000)⟩⟩, .regular ⟨.polynomial 98,[391, 5, 19, 0, 34],⟨areaIndex (3,5,7),true,(110697/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[14, 350, 23, 354, 13],⟨areaIndex (0,7,9),true,(5957/25000)⟩⟩, .regular ⟨.polynomial 100,[2, 351, 361, 355, 14],⟨areaIndex (3,7,9),true,(52921/500000)⟩⟩,
   .regular ⟨.polynomial 101,[8, 352, 356, 32, 34],⟨areaIndex (4,7,8),true,(149591/1000000)⟩⟩, .regular ⟨.polynomial 101,[9, 353, 357, 33, 16],⟨areaIndex (5,7,9),true,(2101/10000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(2101/10000)⟩, ⟨areaIndex (4,7,8),true,(149591/1000000)⟩, ⟨areaIndex (3,7,9),true,(52921/500000)⟩,
   ⟨areaIndex (0,7,9),true,(5957/25000)⟩, ⟨areaIndex (3,5,7),true,(110697/1000000)⟩, ⟨areaIndex (3,4,7),true,(142971/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(81457/250000)⟩, ⟨areaIndex (1,5,9),true,(154857/500000)⟩, ⟨areaIndex (0,5,9),true,(80457/500000)⟩,
   ⟨areaIndex (0,3,5),true,(165141/1000000)⟩, ⟨areaIndex (4,5,7),true,(89171/250000)⟩, ⟨areaIndex (3,8,9),true,(11189/40000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 102,[28, 366, 391, 15, 32],⟨areaIndex (1,5,8),true,(230481/1000000)⟩⟩, .regular ⟨.polynomial 103,[395, 35, 392, 2, 32],⟨areaIndex (4,5,8),true,(56179/500000)⟩⟩,
   .regular ⟨.polynomial 92,[388, 2, 9, 31, 49],⟨areaIndex (1,7,9),true,(4021/20000)⟩⟩, .regular ⟨.polynomial 104,[37, 23, 357, 398, 3, 397, 42],⟨areaIndex (5,8,9),true,(62077/250000)⟩⟩,
   .regular ⟨.polynomial 105,[368, 12, 358, 13, 6, 395, 29],⟨areaIndex (0,5,7),true,(7397/62500)⟩⟩, .regular ⟨.polynomial 106,[371, 8, 1, 401, 16, 0, 50],⟨areaIndex (0,7,8),true,(151419/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[25, 32, 74, 385, 19, 5, 47],⟨areaIndex (1,8,9),true,(43599/125000)⟩⟩, .regular ⟨.polynomial 107,[361, 23, 0, 11, 4, 373, 52],⟨areaIndex (1,7,8),true,(199859/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[362, 20, 60, 12, 366, 374, 53],⟨areaIndex (4,7,8),true,(151001/1000000)⟩⟩, .regular ⟨.polynomial 60,[51, 367, 16, 382, 395, 19, 56],⟨areaIndex (1,4,7),true,(54311/200000)⟩⟩,
   .regular ⟨.polynomial 62,[19, 62, 376, 30, 401, 378, 325],⟨areaIndex (0,3,8),true,(41823/250000)⟩⟩, .regular ⟨.polynomial 94,[23, 365, 9, 13, 377, 369, 47],⟨areaIndex (3,4,8),true,(93359/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(93359/500000)⟩, ⟨areaIndex (0,3,8),true,(41823/250000)⟩, ⟨areaIndex (1,4,7),true,(54311/200000)⟩,
   ⟨areaIndex (4,7,8),true,(151001/1000000)⟩, ⟨areaIndex (1,7,8),true,(199859/1000000)⟩, ⟨areaIndex (1,8,9),true,(43599/125000)⟩,
   ⟨areaIndex (0,7,8),true,(151419/1000000)⟩, ⟨areaIndex (0,5,7),true,(7397/62500)⟩, ⟨areaIndex (5,8,9),true,(62077/250000)⟩,
   ⟨areaIndex (1,7,9),true,(4021/20000)⟩, ⟨areaIndex (4,5,8),true,(56179/500000)⟩, ⟨areaIndex (1,5,8),true,(230481/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 66,[18, 408, 395],⟨areaIndex (0,1,3),true,(127957/250000)⟩⟩, .regular ⟨.polynomial 67,[2, 407, 1],⟨areaIndex (0,3,4),true,(44701/100000)⟩⟩,
   .regular ⟨.polynomial 21,[408, 8, 5],⟨areaIndex (0,4,7),true,(19771/50000)⟩⟩, .regular ⟨.polynomial 68,[398, 5, 20],⟨areaIndex (1,3,4),true,(253763/500000)⟩⟩,
   .regular ⟨.polynomial 69,[399, 8, 380],⟨areaIndex (1,3,8),true,(385859/1000000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (0,1,3),false,(55299/100000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (0,3,4),false,(122043/250000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (0,1,4),false,(246237/500000)⟩⟩,
   .support 108 ⟨areaIndex (1,3,8), areaIndex (0,1,3), areaIndex (0,3,8), (1023/1000)⟩ [3, 2] ⟨areaIndex (0,3,8),true,(554/3125)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[3, 404, 417, 27, 1, 2],⟨areaIndex (0,4,7),false,(407117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,7, false⟩,[3, 10, 416, 1, 418, 7],⟨areaIndex (0,7,8),true,(80657/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, true⟩,[1, 14, 0, 417, 4, 419],⟨areaIndex (0,3,8),false,(43587/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(43587/250000)⟩, ⟨areaIndex (0,7,8),true,(80657/500000)⟩, ⟨areaIndex (0,4,7),false,(407117/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(554/3125)⟩, ⟨areaIndex (0,1,4),false,(246237/500000)⟩, ⟨areaIndex (0,3,4),false,(122043/250000)⟩,
   ⟨areaIndex (0,1,3),false,(55299/100000)⟩, ⟨areaIndex (1,3,8),true,(385859/1000000)⟩, ⟨areaIndex (1,3,4),true,(253763/500000)⟩,
   ⟨areaIndex (0,4,7),true,(19771/50000)⟩, ⟨areaIndex (0,3,4),true,(44701/100000)⟩, ⟨areaIndex (0,1,3),true,(127957/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 3) (u := 0)
    (index := areaIndex (0,3,8)) (low := (554/3125))
    (high := (43587/250000)) hb31
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmpmpmppStage0
