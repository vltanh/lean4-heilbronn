module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmpmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((249829/1000000),(907/1000)), ((3761/31250),(807987/1000000)), ((21133/200000),(788577/1000000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(157/250))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (4177914831/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 2 7 0 1 4 9

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 3 5 0 1 4 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 3 5 0 2 4 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 4 9 0 3 5 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 5 8 0 3 4 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (0,1,4,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,2,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,2,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,4,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,4,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (4,5,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def terms19 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-1),[(0,1,4),(0,4,7)]), ((-1023/1000),[(0,1,4)]), ((1023/1000),[(0,1,7)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def terms27 : SignedPoly := [((-1),[(0,4,9),(0,1,4)]), ((20164/15625),[(0,4,9)]), ((-20164/15625),[(1,4,9)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 9) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation28 : Relation := .fan (0,1,3) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,1,4) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,2,4) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,4,7) 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (1,3,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,3,4) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,3,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,8,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (4,5,7) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 0 4 1 3 5 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 0 4 2 3 5 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 1 3 0 2 4 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 3 8 0 4 5 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 4 7 1 2 3 5

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (1,3,4,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,4,7,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def terms45 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation46 : Relation := .fan (2,4,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def terms48 : SignedPoly := [((-1),[(0,4,7),(0,1,4)]), ((1023/1000),[(0,4,7)]), ((-1023/1000),[(1,4,7)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation49 : Relation := .fan (1,3,4) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hbox hs,
   clause20_holds S hbox hs,
   clause21_holds S hbox hs,
   clause22_holds S hbox hs,
   clause23_holds S hbox hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   clause48_holds S hs,
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 46, 9],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[59, 46, 57, 53, 7],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 2,[48, 32, 47, 33, 9],⟨areaIndex (4,8,9),true,(54147/500000)⟩⟩, .regular ⟨.polynomial 3,[29, 14, 26, 17, 4],⟨areaIndex (2,5,8),true,(13833/125000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 24, 49, 40, 6],⟨areaIndex (0,2,9),true,(1628/15625)⟩⟩, .regular ⟨.polynomial 5,[50, 13, 46, 2, 4],⟨areaIndex (4,7,9),true,(10749/100000)⟩⟩,
   .regular ⟨.polynomial 6,[62, 25, 51, 44, 4, 28, 8],⟨areaIndex (0,2,7),true,(111857/1000000)⟩⟩, .regular ⟨.polynomial 7,[63, 21, 38, 58, 53, 41, 8],⟨areaIndex (0,1,8),true,(125473/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[62, 22, 29, 59, 54, 34, 9],⟨areaIndex (0,2,8),true,(125473/1000000)⟩⟩, .regular ⟨.polynomial 9,[60, 6, 23, 54, 52, 24, 9],⟨areaIndex (0,3,8),true,(49263/500000)⟩⟩,
   .regular ⟨.polynomial 10,[25, 53, 55, 24, 59, 21, 15],⟨areaIndex (5,8,9),true,(14599/125000)⟩⟩, .regular ⟨.polynomial 11,[3, 57, 42],⟨areaIndex (0,1,4),true,(311473/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(311473/1000000)⟩, ⟨areaIndex (5,8,9),true,(14599/125000)⟩, ⟨areaIndex (0,3,8),true,(49263/500000)⟩,
   ⟨areaIndex (0,2,8),true,(125473/1000000)⟩, ⟨areaIndex (0,1,8),true,(125473/1000000)⟩, ⟨areaIndex (0,2,7),true,(111857/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(10749/100000)⟩, ⟨areaIndex (0,2,9),true,(1628/15625)⟩, ⟨areaIndex (2,5,8),true,(13833/125000)⟩,
   ⟨areaIndex (4,8,9),true,(54147/500000)⟩, ⟨areaIndex (0,1,9),true,(25661/250000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[5, 62, 37],⟨areaIndex (0,2,3),true,(297857/1000000)⟩⟩, .regular ⟨.polynomial 13,[4, 59, 34],⟨areaIndex (0,2,4),true,(311473/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 60, 30],⟨areaIndex (0,3,4),true,(142263/500000)⟩⟩, .regular ⟨.polynomial 15,[18, 56, 9],⟨areaIndex (0,4,7),false,(679647/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[37, 12, 27],⟨areaIndex (2,4,5),true,(37083/125000)⟩⟩, .regular ⟨.polynomial 17,[39, 36, 11],⟨areaIndex (2,4,9),true,(29349/100000)⟩⟩,
   .regular ⟨.polynomial 18,[29, 15, 7],⟨areaIndex (4,5,9),true,(159043/500000)⟩⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (0,1,3),false,(357737/500000)⟩⟩,
   .regular ⟨.polynomial 19,[77],⟨areaIndex (0,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 20,[56],⟨areaIndex (0,1,4),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 20,[10],⟨areaIndex (1,3,4),false,(688527/1000000)⟩⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (2,4,9),false,(87917/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(87917/125000)⟩, ⟨areaIndex (1,3,4),false,(688527/1000000)⟩, ⟨areaIndex (0,1,4),false,(721/1000)⟩,
   ⟨areaIndex (0,3,4),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(357737/500000)⟩, ⟨areaIndex (4,5,9),true,(159043/500000)⟩,
   ⟨areaIndex (2,4,9),true,(29349/100000)⟩, ⟨areaIndex (2,4,5),true,(37083/125000)⟩, ⟨areaIndex (0,4,7),false,(679647/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(142263/500000)⟩, ⟨areaIndex (0,2,4),true,(311473/1000000)⟩, ⟨areaIndex (0,2,3),true,(297857/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 21,[6],⟨areaIndex (2,4,5),false,(70651/100000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (2,5,9),false,(340957/500000)⟩⟩,
   .regular ⟨.polynomial 23,[41],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩, .support 24 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [15, 11] ⟨areaIndex (0,1,7),true,(5227/50000)⟩,
   .regular ⟨.polynomial 25,[45],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 26,[12],⟨areaIndex (2,3,4),false,(87917/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[10, 63, 80, 2, 8, 9],⟨areaIndex (0,4,7),false,(313641/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[9, 62, 77, 23, 29, 34],⟨areaIndex (0,8,9),false,(159961/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[10, 63, 78, 24, 12, 9],⟨areaIndex (1,3,8),false,(309249/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[11, 64, 79, 25, 26, 71, 55],⟨areaIndex (2,7,8),true,(11929/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[38, 46, 75, 84, 77, 48, 23],⟨areaIndex (5,7,8),true,(95811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[4, 45, 77, 81, 84, 50, 47],⟨areaIndex (3,8,9),true,(1884/15625)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(1884/15625)⟩, ⟨areaIndex (5,7,8),true,(95811/1000000)⟩, ⟨areaIndex (2,7,8),true,(11929/125000)⟩,
   ⟨areaIndex (1,3,8),false,(309249/500000)⟩, ⟨areaIndex (0,8,9),false,(159961/250000)⟩, ⟨areaIndex (0,4,7),false,(313641/500000)⟩,
   ⟨areaIndex (2,3,4),false,(87917/125000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,1,7),true,(5227/50000)⟩,
   ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,5,9),false,(340957/500000)⟩, ⟨areaIndex (2,4,5),false,(70651/100000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[4, 44, 77, 78, 21, 52, 51],⟨areaIndex (3,4,7),true,(120837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 50, 66, 70, 73, 61, 55],⟨areaIndex (2,7,9),true,(120967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 1, 60, 63, 96, 95, 26],⟨areaIndex (0,1,7),true,(73241/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 2, 61, 64, 76, 71, 70],⟨areaIndex (1,7,8),true,(58797/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[15, 51, 36, 61, 16, 14],⟨areaIndex (2,8,9),false,(303967/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 49, 3, 7, 68, 57, 56],⟨areaIndex (3,4,7),true,(121453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[43, 53, 56, 58, 99, 30, 97],⟨areaIndex (0,1,8),true,(157407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[44, 54, 57, 59, 30, 29, 96],⟨areaIndex (0,2,8),true,(160409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[45, 55, 58, 60, 94, 91, 88],⟨areaIndex (0,7,8),true,(61309/500000)⟩⟩, .support 27 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [90, 23] ⟨areaIndex (1,4,9),true,(153131/500000)⟩,
   .regular ⟨.polynomial 28,[7, 96, 79],⟨areaIndex (0,1,3),true,(166241/500000)⟩⟩, .regular ⟨.polynomial 29,[4, 93, 78],⟨areaIndex (0,1,4),true,(343407/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(343407/1000000)⟩, ⟨areaIndex (0,1,3),true,(166241/500000)⟩, ⟨areaIndex (1,4,9),true,(153131/500000)⟩,
   ⟨areaIndex (0,7,8),true,(61309/500000)⟩, ⟨areaIndex (0,2,8),true,(160409/1000000)⟩, ⟨areaIndex (0,1,8),true,(157407/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(121453/1000000)⟩, ⟨areaIndex (2,8,9),false,(303967/500000)⟩, ⟨areaIndex (1,7,8),true,(58797/500000)⟩,
   ⟨areaIndex (0,1,7),true,(73241/500000)⟩, ⟨areaIndex (2,7,9),true,(120967/1000000)⟩, ⟨areaIndex (3,4,7),true,(120837/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[4, 94, 69],⟨areaIndex (0,2,4),true,(346409/1000000)⟩⟩, .regular ⟨.polynomial 31,[95, 4, 59],⟨areaIndex (0,4,7),true,(154309/500000)⟩⟩,
   .regular ⟨.polynomial 32,[83, 10, 63],⟨areaIndex (1,3,8),true,(151797/500000)⟩⟩, .regular ⟨.polynomial 33,[76, 73, 9],⟨areaIndex (2,3,4),true,(307453/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[77, 18, 65],⟨areaIndex (2,3,8),true,(35179/125000)⟩⟩, .regular ⟨.polynomial 35,[19, 15, 61],⟨areaIndex (2,8,9),true,(309399/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[65, 64, 19],⟨areaIndex (4,5,7),true,(281811/1000000)⟩⟩, .regular ⟨.polynomial 1,[113, 100, 7, 50, 61],⟨areaIndex (0,1,9),true,(56899/500000)⟩⟩,
   .regular ⟨.polynomial 37,[111, 101, 0, 104, 34],⟨areaIndex (0,5,9),true,(20839/200000)⟩⟩, .regular ⟨.polynomial 2,[103, 11, 102, 88, 35],⟨areaIndex (4,8,9),true,(129021/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[103, 66, 99, 0, 26],⟨areaIndex (4,7,9),true,(14953/125000)⟩⟩, .regular ⟨.polynomial 38,[93, 105, 73, 11, 8, 107, 38],⟨areaIndex (1,5,8),true,(137109/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(137109/1000000)⟩, ⟨areaIndex (4,7,9),true,(14953/125000)⟩, ⟨areaIndex (4,8,9),true,(129021/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(20839/200000)⟩, ⟨areaIndex (0,1,9),true,(56899/500000)⟩, ⟨areaIndex (4,5,7),true,(281811/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(309399/1000000)⟩, ⟨areaIndex (2,3,8),true,(35179/125000)⟩, ⟨areaIndex (2,3,4),true,(307453/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(151797/500000)⟩, ⟨areaIndex (0,4,7),true,(154309/500000)⟩, ⟨areaIndex (0,2,4),true,(346409/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[86, 106, 74, 11, 7, 108, 39],⟨areaIndex (2,5,8),true,(134637/1000000)⟩⟩, .regular ⟨.polynomial 40,[12, 94, 83, 14, 11, 101, 38],⟨areaIndex (0,2,7),true,(133383/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[110, 26, 5, 78, 107, 76, 35],⟨areaIndex (0,3,8),true,(13569/125000)⟩⟩, .regular ⟨.polynomial 42,[103, 8, 97, 85, 102, 21, 34],⟨areaIndex (1,4,7),true,(10567/100000)⟩⟩,
   .regular ⟨.polynomial 10,[79, 107, 109, 78, 113, 75, 43],⟨areaIndex (5,8,9),true,(11/80)⟩⟩, .regular ⟨.polynomial 12,[3, 115, 90],⟨areaIndex (0,2,3),true,(319383/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 112, 82],⟨areaIndex (0,3,4),true,(36819/125000)⟩⟩, .regular ⟨.polynomial 43,[100, 3, 25],⟨areaIndex (1,3,4),true,(320123/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[4, 96, 9],⟨areaIndex (1,4,9),true,(159147/500000)⟩⟩, .regular ⟨.polynomial 16,[90, 8, 80],⟨areaIndex (2,4,5),true,(320637/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[92, 32, 11],⟨areaIndex (2,4,9),true,(333591/1000000)⟩⟩, .regular ⟨.polynomial 18,[82, 13, 6],⟨areaIndex (4,5,9),true,(359521/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(359521/1000000)⟩, ⟨areaIndex (2,4,9),true,(333591/1000000)⟩, ⟨areaIndex (2,4,5),true,(320637/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(159147/500000)⟩, ⟨areaIndex (1,3,4),true,(320123/1000000)⟩, ⟨areaIndex (0,3,4),true,(36819/125000)⟩,
   ⟨areaIndex (0,2,3),true,(319383/1000000)⟩, ⟨areaIndex (5,8,9),true,(11/80)⟩, ⟨areaIndex (1,4,7),true,(10567/100000)⟩,
   ⟨areaIndex (0,3,8),true,(13569/125000)⟩, ⟨areaIndex (0,2,7),true,(133383/1000000)⟩, ⟨areaIndex (2,5,8),true,(134637/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 19,[5],⟨areaIndex (0,1,3),false,(88181/125000)⟩⟩, .regular ⟨.polynomial 19,[26],⟨areaIndex (0,3,4),false,(333759/500000)⟩⟩,
   .regular ⟨.polynomial 20,[6],⟨areaIndex (0,1,4),false,(679877/1000000)⟩⟩, .regular ⟨.polynomial 20,[27],⟨areaIndex (1,3,4),false,(656593/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (2,4,9),false,(679363/1000000)⟩⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (2,4,5),false,(666409/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[6],⟨areaIndex (2,5,9),false,(640479/1000000)⟩⟩, .support 45 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [25, 47] ⟨areaIndex (0,2,9),true,(57941/500000)⟩,
   .regular ⟨.polynomial 26,[10],⟨areaIndex (2,3,4),false,(679363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[8, 114, 131, 42, 124, 21, 95],⟨areaIndex (5,7,8),true,(49407/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[7, 113, 128, 39, 26, 85],⟨areaIndex (0,8,9),false,(77973/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[8, 114, 129, 40, 21, 121, 105],⟨areaIndex (2,7,8),true,(98523/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(98523/1000000)⟩, ⟨areaIndex (0,8,9),false,(77973/125000)⟩, ⟨areaIndex (5,7,8),true,(49407/500000)⟩,
   ⟨areaIndex (2,3,4),false,(679363/1000000)⟩, ⟨areaIndex (0,2,9),true,(57941/500000)⟩, ⟨areaIndex (2,5,9),false,(640479/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(666409/1000000)⟩, ⟨areaIndex (2,4,9),false,(679363/1000000)⟩, ⟨areaIndex (1,3,4),false,(656593/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(679877/1000000)⟩, ⟨areaIndex (0,3,4),false,(333759/500000)⟩, ⟨areaIndex (0,1,3),false,(88181/125000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 115, 130, 41, 129, 15],⟨areaIndex (4,8,9),true,(138471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[2, 93, 126, 40, 18, 101, 100],⟨areaIndex (3,4,7),true,(123049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 94, 127, 41, 131, 1],⟨areaIndex (4,7,9),true,(124113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 1, 23, 120, 123, 111, 16],⟨areaIndex (2,7,9),true,(127077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 2, 110, 113, 146, 41, 40],⟨areaIndex (0,1,7),true,(80031/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[11, 100, 28, 110, 12, 10],⟨areaIndex (2,8,9),false,(579129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[0, 98, 2, 6, 143, 133, 33],⟨areaIndex (0,5,7),true,(11863/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 99, 3, 7, 39, 107, 106],⟨areaIndex (3,4,7),true,(63719/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[93, 103, 106, 108, 45, 44, 147],⟨areaIndex (0,1,8),true,(2672/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[94, 104, 107, 109, 27, 44, 146],⟨areaIndex (0,2,8),true,(847/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[95, 105, 108, 110, 144, 44, 3],⟨areaIndex (0,7,8),true,(127637/1000000)⟩⟩, .support 27 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [140, 20] ⟨areaIndex (1,4,9),true,(328377/1000000)⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(328377/1000000)⟩, ⟨areaIndex (0,7,8),true,(127637/1000000)⟩, ⟨areaIndex (0,2,8),true,(847/5000)⟩,
   ⟨areaIndex (0,1,8),true,(2672/15625)⟩, ⟨areaIndex (3,4,7),true,(63719/500000)⟩, ⟨areaIndex (0,5,7),true,(11863/125000)⟩,
   ⟨areaIndex (2,8,9),false,(579129/1000000)⟩, ⟨areaIndex (0,1,7),true,(80031/500000)⟩, ⟨areaIndex (2,7,9),true,(127077/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(124113/1000000)⟩, ⟨areaIndex (3,4,7),true,(123049/1000000)⟩, ⟨areaIndex (4,8,9),true,(138471/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 28,[7, 146, 129],⟨areaIndex (0,1,3),true,(173031/500000)⟩⟩, .regular ⟨.polynomial 29,[4, 143, 128],⟨areaIndex (0,1,4),true,(22313/62500)⟩⟩,
   .regular ⟨.polynomial 30,[4, 144, 119],⟨areaIndex (0,2,4),true,(1777/5000)⟩⟩, .regular ⟨.polynomial 31,[145, 4, 109],⟨areaIndex (0,4,7),true,(313637/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[125, 122, 8],⟨areaIndex (2,3,4),true,(156719/500000)⟩⟩, .regular ⟨.polynomial 34,[126, 17, 114],⟨areaIndex (2,3,8),true,(284523/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[124, 14, 15],⟨areaIndex (2,4,9),true,(34419/100000)⟩⟩, .regular ⟨.polynomial 35,[19, 15, 111],⟨areaIndex (2,8,9),true,(1593/5000)⟩⟩,
   .regular ⟨.polynomial 36,[115, 114, 22],⟨areaIndex (4,5,7),true,(142407/500000)⟩⟩, .regular ⟨.polynomial 1,[163, 150, 7, 25, 111],⟨areaIndex (0,1,9),true,(6007/50000)⟩⟩,
   .regular ⟨.polynomial 37,[161, 151, 0, 154, 31],⟨areaIndex (0,5,9),true,(22273/200000)⟩⟩, .regular ⟨.polynomial 47,[146, 4, 143, 37, 28],⟨areaIndex (1,2,4),true,(19307/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(19307/200000)⟩, ⟨areaIndex (0,5,9),true,(22273/200000)⟩, ⟨areaIndex (0,1,9),true,(6007/50000)⟩,
   ⟨areaIndex (4,5,7),true,(142407/500000)⟩, ⟨areaIndex (2,8,9),true,(1593/5000)⟩, ⟨areaIndex (2,4,9),true,(34419/100000)⟩,
   ⟨areaIndex (2,3,8),true,(284523/1000000)⟩, ⟨areaIndex (2,3,4),true,(156719/500000)⟩, ⟨areaIndex (0,4,7),true,(313637/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(1777/5000)⟩, ⟨areaIndex (0,1,4),true,(22313/62500)⟩, ⟨areaIndex (0,1,3),true,(173031/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 2,[154, 12, 153, 139, 33],⟨areaIndex (4,8,9),true,(2797/20000)⟩⟩, .regular ⟨.polynomial 5,[154, 117, 150, 0, 26],⟨areaIndex (4,7,9),true,(62159/500000)⟩⟩,
   .regular ⟨.polynomial 39,[136, 156, 124, 11, 8, 158, 36],⟨areaIndex (2,5,8),true,(36777/250000)⟩⟩, .regular ⟨.polynomial 40,[12, 144, 133, 14, 11, 151, 35],⟨areaIndex (0,2,7),true,(71889/500000)⟩⟩,
   .regular ⟨.polynomial 42,[152, 7, 146, 134, 151, 20, 83],⟨areaIndex (1,4,7),true,(106829/1000000)⟩⟩, .regular ⟨.polynomial 10,[128, 156, 158, 127, 162, 124, 39],⟨areaIndex (5,8,9),true,(148517/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[2, 164, 139],⟨areaIndex (0,2,3),true,(164889/500000)⟩⟩, .regular ⟨.polynomial 43,[148, 2, 23],⟨areaIndex (1,3,4),true,(327267/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[137, 5, 127],⟨areaIndex (2,4,5),true,(83277/250000)⟩⟩, .regular ⟨.polynomial 17,[139, 29, 7],⟨areaIndex (2,4,9),true,(68879/200000)⟩⟩,
   .regular ⟨.polynomial 18,[129, 9, 4],⟨areaIndex (4,5,9),true,(381367/1000000)⟩⟩, .regular ⟨.polynomial 19,[22],⟨areaIndex (0,3,4),false,(326969/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(326969/500000)⟩, ⟨areaIndex (4,5,9),true,(381367/1000000)⟩, ⟨areaIndex (2,4,9),true,(68879/200000)⟩,
   ⟨areaIndex (2,4,5),true,(83277/250000)⟩, ⟨areaIndex (1,3,4),true,(327267/1000000)⟩, ⟨areaIndex (0,2,3),true,(164889/500000)⟩,
   ⟨areaIndex (5,8,9),true,(148517/1000000)⟩, ⟨areaIndex (1,4,7),true,(106829/1000000)⟩, ⟨areaIndex (0,2,7),true,(71889/500000)⟩,
   ⟨areaIndex (2,5,8),true,(36777/250000)⟩, ⟨areaIndex (4,7,9),true,(62159/500000)⟩, ⟨areaIndex (4,8,9),true,(2797/20000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 20,[4],⟨areaIndex (0,1,4),false,(672733/1000000)⟩⟩, .regular ⟨.polynomial 20,[23],⟨areaIndex (1,3,4),false,(40187/62500)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,9),false,(166723/250000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,5),false,(131121/200000)⟩⟩,
   .regular ⟨.polynomial 22,[5],⟨areaIndex (2,5,9),false,(618633/1000000)⟩⟩, .support 48 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [25, 4] ⟨areaIndex (1,4,7),true,(53693/500000)⟩,
   .support 45 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [22, 43] ⟨areaIndex (0,2,9),true,(12433/100000)⟩, .regular ⟨.polynomial 26,[10],⟨areaIndex (2,3,4),false,(166723/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[7, 159, 174, 35, 22, 131],⟨areaIndex (0,8,9),false,(124037/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[8, 160, 175, 36, 17, 167, 151],⟨areaIndex (2,7,8),true,(100019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 161, 176, 37, 175, 34],⟨areaIndex (4,8,9),true,(28267/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[134, 21, 172, 31, 189, 23, 167],⟨areaIndex (1,2,7),true,(93373/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(93373/1000000)⟩, ⟨areaIndex (4,8,9),true,(28267/200000)⟩, ⟨areaIndex (2,7,8),true,(100019/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(124037/200000)⟩, ⟨areaIndex (2,3,4),false,(166723/250000)⟩, ⟨areaIndex (0,2,9),true,(12433/100000)⟩,
   ⟨areaIndex (1,4,7),true,(53693/500000)⟩, ⟨areaIndex (2,5,9),false,(618633/1000000)⟩, ⟨areaIndex (2,4,5),false,(131121/200000)⟩,
   ⟨areaIndex (2,4,9),false,(166723/250000)⟩, ⟨areaIndex (1,3,4),false,(40187/62500)⟩, ⟨areaIndex (0,1,4),false,(672733/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 140, 173, 37, 177, 1],⟨areaIndex (4,7,9),true,(62631/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 41, 7, 166, 169, 157, 15],⟨areaIndex (2,7,9),true,(1617/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 42, 156, 159, 192, 37, 36],⟨areaIndex (0,1,7),true,(82553/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[11, 146, 24, 156, 12, 10],⟨areaIndex (2,8,9),false,(282723/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[0, 144, 2, 6, 189, 179, 29],⟨areaIndex (0,5,7),true,(12031/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 145, 3, 7, 36, 153, 152],⟨areaIndex (3,4,7),true,(25851/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[139, 149, 152, 154, 41, 40, 193],⟨areaIndex (0,1,8),true,(21917/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[140, 150, 153, 155, 24, 40, 192],⟨areaIndex (0,2,8),true,(172487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[141, 151, 154, 156, 190, 40, 3],⟨areaIndex (0,7,8),true,(2573/20000)⟩⟩, .support 27 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [186, 20] ⟨areaIndex (1,4,9),true,(332219/1000000)⟩,
   .regular ⟨.polynomial 28,[7, 192, 175],⟨areaIndex (0,1,3),true,(175553/500000)⟩⟩, .regular ⟨.polynomial 29,[4, 189, 174],⟨areaIndex (0,1,4),true,(45167/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(45167/125000)⟩, ⟨areaIndex (0,1,3),true,(175553/500000)⟩, ⟨areaIndex (1,4,9),true,(332219/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(2573/20000)⟩, ⟨areaIndex (0,2,8),true,(172487/1000000)⟩, ⟨areaIndex (0,1,8),true,(21917/125000)⟩,
   ⟨areaIndex (3,4,7),true,(25851/200000)⟩, ⟨areaIndex (0,5,7),true,(12031/125000)⟩, ⟨areaIndex (2,8,9),false,(282723/500000)⟩,
   ⟨areaIndex (0,1,7),true,(82553/500000)⟩, ⟨areaIndex (2,7,9),true,(1617/12500)⟩, ⟨areaIndex (4,7,9),true,(62631/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 30,[4, 190, 165],⟨areaIndex (0,2,4),true,(358487/1000000)⟩⟩, .regular ⟨.polynomial 31,[191, 4, 155],⟨areaIndex (0,4,7),true,(6293/20000)⟩⟩,
   .regular ⟨.polynomial 49,[179, 20, 8],⟨areaIndex (1,3,4),true,(329641/1000000)⟩⟩, .regular ⟨.polynomial 33,[172, 169, 9],⟨areaIndex (2,3,4),true,(63051/200000)⟩⟩,
   .regular ⟨.polynomial 34,[173, 18, 161],⟨areaIndex (2,3,8),true,(286019/1000000)⟩⟩, .regular ⟨.polynomial 46,[171, 15, 16],⟨areaIndex (2,4,9),true,(173811/500000)⟩⟩,
   .regular ⟨.polynomial 35,[20, 16, 158],⟨areaIndex (2,8,9),true,(322379/1000000)⟩⟩, .regular ⟨.polynomial 1,[209, 196, 7, 24, 157],⟨areaIndex (0,1,9),true,(124171/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[207, 197, 0, 200, 31],⟨areaIndex (0,5,9),true,(22621/200000)⟩⟩, .regular ⟨.polynomial 47,[192, 3, 189, 36, 28],⟨areaIndex (1,2,4),true,(20467/200000)⟩⟩,
   .regular ⟨.polynomial 2,[200, 12, 199, 185, 33],⟨areaIndex (4,8,9),true,(70933/500000)⟩⟩, .regular ⟨.polynomial 5,[200, 163, 196, 0, 26],⟨areaIndex (4,7,9),true,(62671/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(62671/500000)⟩, ⟨areaIndex (4,8,9),true,(70933/500000)⟩, ⟨areaIndex (1,2,4),true,(20467/200000)⟩,
   ⟨areaIndex (0,5,9),true,(22621/200000)⟩, ⟨areaIndex (0,1,9),true,(124171/1000000)⟩, ⟨areaIndex (2,8,9),true,(322379/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(173811/500000)⟩, ⟨areaIndex (2,3,8),true,(286019/1000000)⟩, ⟨areaIndex (2,3,4),true,(63051/200000)⟩,
   ⟨areaIndex (1,3,4),true,(329641/1000000)⟩, ⟨areaIndex (0,4,7),true,(6293/20000)⟩, ⟨areaIndex (0,2,4),true,(358487/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 39,[182, 202, 170, 11, 7, 204, 36],⟨areaIndex (2,5,8),true,(30163/200000)⟩⟩, .regular ⟨.polynomial 40,[12, 190, 179, 14, 11, 197, 35],⟨areaIndex (0,2,7),true,(74071/500000)⟩⟩,
   .regular ⟨.polynomial 10,[173, 201, 203, 172, 207, 169, 38],⟨areaIndex (5,8,9),true,(151601/1000000)⟩⟩, .regular ⟨.polynomial 12,[1, 209, 184],⟨areaIndex (0,2,3),true,(167071/500000)⟩⟩,
   .regular ⟨.polynomial 16,[181, 3, 171],⟨areaIndex (2,4,5),true,(67363/200000)⟩⟩, .regular ⟨.polynomial 17,[183, 27, 5],⟨areaIndex (2,4,9),true,(173851/500000)⟩⟩,
   .regular ⟨.polynomial 18,[173, 7, 3],⟨areaIndex (4,5,9),true,(386467/1000000)⟩⟩, .regular ⟨.polynomial 19,[20],⟨areaIndex (0,3,4),false,(324447/500000)⟩⟩,
   .regular ⟨.polynomial 20,[17],⟨areaIndex (0,1,4),false,(670359/1000000)⟩⟩, .regular ⟨.polynomial 20,[21],⟨areaIndex (1,3,4),false,(79833/125000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,9),false,(132637/200000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,5),false,(326149/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(326149/500000)⟩, ⟨areaIndex (2,4,9),false,(132637/200000)⟩, ⟨areaIndex (1,3,4),false,(79833/125000)⟩,
   ⟨areaIndex (0,1,4),false,(670359/1000000)⟩, ⟨areaIndex (0,3,4),false,(324447/500000)⟩, ⟨areaIndex (4,5,9),true,(386467/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(173851/500000)⟩, ⟨areaIndex (2,4,5),true,(67363/200000)⟩, ⟨areaIndex (0,2,3),true,(167071/500000)⟩,
   ⟨areaIndex (5,8,9),true,(151601/1000000)⟩, ⟨areaIndex (0,2,7),true,(74071/500000)⟩, ⟨areaIndex (2,5,8),true,(30163/200000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 22,[5],⟨areaIndex (2,5,9),false,(613533/1000000)⟩⟩, .support 48 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [23, 4] ⟨areaIndex (1,4,7),true,(108463/1000000)⟩,
   .support 45 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [19, 41] ⟨areaIndex (0,2,9),true,(126939/1000000)⟩, .regular ⟨.polynomial 26,[10],⟨areaIndex (2,3,4),false,(132637/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[7, 203, 218, 33, 20, 175],⟨areaIndex (0,8,9),false,(123741/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[8, 204, 219, 34, 15, 41, 195],⟨areaIndex (2,7,8),true,(100701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 205, 220, 35, 219, 32],⟨areaIndex (4,8,9),true,(142369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[178, 19, 216, 29, 233, 21, 211],⟨areaIndex (1,2,7),true,(46993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 184, 217, 35, 221, 1],⟨areaIndex (4,7,9),true,(125717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 39, 7, 210, 213, 201, 15],⟨areaIndex (2,7,9),true,(16261/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 40, 200, 203, 236, 35, 34],⟨areaIndex (0,1,7),true,(20853/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[11, 190, 22, 200, 12, 10],⟨areaIndex (2,8,9),false,(280777/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(280777/500000)⟩, ⟨areaIndex (0,1,7),true,(20853/125000)⟩, ⟨areaIndex (2,7,9),true,(16261/125000)⟩,
   ⟨areaIndex (4,7,9),true,(125717/1000000)⟩, ⟨areaIndex (1,2,7),true,(46993/500000)⟩, ⟨areaIndex (4,8,9),true,(142369/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(100701/1000000)⟩, ⟨areaIndex (0,8,9),false,(123741/200000)⟩, ⟨areaIndex (2,3,4),false,(132637/200000)⟩,
   ⟨areaIndex (0,2,9),true,(126939/1000000)⟩, ⟨areaIndex (1,4,7),true,(108463/1000000)⟩, ⟨areaIndex (2,5,9),false,(613533/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[0, 188, 2, 6, 233, 223, 27],⟨areaIndex (0,5,7),true,(19321/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 189, 3, 7, 33, 197, 196],⟨areaIndex (3,4,7),true,(8113/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[183, 193, 196, 198, 39, 38, 237],⟨areaIndex (0,1,8),true,(176829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[184, 194, 197, 199, 23, 38, 236],⟨areaIndex (0,2,8),true,(86837/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[185, 195, 198, 200, 234, 38, 3],⟨areaIndex (0,7,8),true,(32217/250000)⟩⟩, .support 27 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [230, 20] ⟨areaIndex (1,4,9),true,(66699/200000)⟩,
   .regular ⟨.polynomial 28,[7, 236, 219],⟨areaIndex (0,1,3),true,(44103/125000)⟩⟩, .regular ⟨.polynomial 29,[4, 233, 218],⟨areaIndex (0,1,4),true,(362829/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 234, 209],⟨areaIndex (0,2,4),true,(179837/500000)⟩⟩, .regular ⟨.polynomial 31,[235, 4, 199],⟨areaIndex (0,4,7),true,(78717/250000)⟩⟩,
   .regular ⟨.polynomial 49,[223, 20, 8],⟨areaIndex (1,3,4),true,(331271/1000000)⟩⟩, .regular ⟨.polynomial 33,[216, 213, 9],⟨areaIndex (2,3,4),true,(9869/31250)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(9869/31250)⟩, ⟨areaIndex (1,3,4),true,(331271/1000000)⟩, ⟨areaIndex (0,4,7),true,(78717/250000)⟩,
   ⟨areaIndex (0,2,4),true,(179837/500000)⟩, ⟨areaIndex (0,1,4),true,(362829/1000000)⟩, ⟨areaIndex (0,1,3),true,(44103/125000)⟩,
   ⟨areaIndex (1,4,9),true,(66699/200000)⟩, ⟨areaIndex (0,7,8),true,(32217/250000)⟩, ⟨areaIndex (0,2,8),true,(86837/500000)⟩,
   ⟨areaIndex (0,1,8),true,(176829/1000000)⟩, ⟨areaIndex (3,4,7),true,(8113/62500)⟩, ⟨areaIndex (0,5,7),true,(19321/200000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 34,[217, 18, 205],⟨areaIndex (2,3,8),true,(286701/1000000)⟩⟩, .regular ⟨.polynomial 46,[215, 15, 16],⟨areaIndex (2,4,9),true,(69761/200000)⟩⟩,
   .regular ⟨.polynomial 35,[20, 16, 202],⟨areaIndex (2,8,9),true,(323789/1000000)⟩⟩, .regular ⟨.polynomial 1,[253, 240, 7, 24, 201],⟨areaIndex (0,1,9),true,(7841/62500)⟩⟩,
   .regular ⟨.polynomial 37,[251, 241, 0, 244, 31],⟨areaIndex (0,5,9),true,(28421/250000)⟩⟩, .regular ⟨.polynomial 47,[236, 3, 233, 36, 28],⟨areaIndex (1,2,4),true,(103927/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[244, 12, 243, 229, 33],⟨areaIndex (4,8,9),true,(71273/500000)⟩⟩, .regular ⟨.polynomial 5,[244, 207, 240, 0, 26],⟨areaIndex (4,7,9),true,(7859/62500)⟩⟩,
   .regular ⟨.polynomial 39,[226, 246, 214, 11, 7, 248, 36],⟨areaIndex (2,5,8),true,(30451/200000)⟩⟩, .regular ⟨.polynomial 40,[12, 234, 223, 14, 11, 241, 35],⟨areaIndex (0,2,7),true,(149601/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[217, 245, 247, 216, 251, 213, 38],⟨areaIndex (5,8,9),true,(152779/1000000)⟩⟩, .regular ⟨.polynomial 12,[1, 253, 228],⟨areaIndex (0,2,3),true,(335601/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(335601/1000000)⟩, ⟨areaIndex (5,8,9),true,(152779/1000000)⟩, ⟨areaIndex (0,2,7),true,(149601/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(30451/200000)⟩, ⟨areaIndex (4,7,9),true,(7859/62500)⟩, ⟨areaIndex (4,8,9),true,(71273/500000)⟩,
   ⟨areaIndex (1,2,4),true,(103927/1000000)⟩, ⟨areaIndex (0,5,9),true,(28421/250000)⟩, ⟨areaIndex (0,1,9),true,(7841/62500)⟩,
   ⟨areaIndex (2,8,9),true,(323789/1000000)⟩, ⟨areaIndex (2,4,9),true,(69761/200000)⟩, ⟨areaIndex (2,3,8),true,(286701/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 16,[225, 3, 215],⟨areaIndex (2,4,5),true,(67651/200000)⟩⟩, .regular ⟨.polynomial 17,[227, 27, 5],⟨areaIndex (2,4,9),true,(10901/31250)⟩⟩,
   .regular ⟨.polynomial 18,[217, 7, 3],⟨areaIndex (4,5,9),true,(15533/40000)⟩⟩, .regular ⟨.polynomial 19,[20],⟨areaIndex (0,3,4),false,(80897/125000)⟩⟩,
   .regular ⟨.polynomial 20,[17],⟨areaIndex (0,1,4),false,(668729/1000000)⟩⟩, .regular ⟨.polynomial 20,[21],⟨areaIndex (1,3,4),false,(637171/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,9),false,(132349/200000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,5),false,(20349/31250)⟩⟩,
   .regular ⟨.polynomial 22,[5],⟨areaIndex (2,5,9),false,(24467/40000)⟩⟩, .support 48 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [23, 4] ⟨areaIndex (1,4,7),true,(1363/12500)⟩,
   .support 45 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [19, 41] ⟨areaIndex (0,2,9),true,(127963/1000000)⟩, .regular ⟨.polynomial 26,[10],⟨areaIndex (2,3,4),false,(132349/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(132349/200000)⟩, ⟨areaIndex (0,2,9),true,(127963/1000000)⟩, ⟨areaIndex (1,4,7),true,(1363/12500)⟩,
   ⟨areaIndex (2,5,9),false,(24467/40000)⟩, ⟨areaIndex (2,4,5),false,(20349/31250)⟩, ⟨areaIndex (2,4,9),false,(132349/200000)⟩,
   ⟨areaIndex (1,3,4),false,(637171/1000000)⟩, ⟨areaIndex (0,1,4),false,(668729/1000000)⟩, ⟨areaIndex (0,3,4),false,(80897/125000)⟩,
   ⟨areaIndex (4,5,9),true,(15533/40000)⟩, ⟨areaIndex (2,4,9),true,(10901/31250)⟩, ⟨areaIndex (2,4,5),true,(67651/200000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[7, 247, 262, 33, 20, 219],⟨areaIndex (0,8,9),false,(617889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[8, 248, 263, 34, 15, 41, 239],⟨areaIndex (2,7,8),true,(6313/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 249, 264, 35, 263, 32],⟨areaIndex (4,8,9),true,(142893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[222, 19, 260, 29, 277, 21, 255],⟨areaIndex (1,2,7),true,(47077/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 228, 261, 35, 265, 1],⟨areaIndex (4,7,9),true,(62981/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 39, 7, 254, 257, 245, 15],⟨areaIndex (2,7,9),true,(6517/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 40, 244, 247, 280, 35, 34],⟨areaIndex (0,1,7),true,(41859/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[11, 234, 22, 244, 12, 10],⟨areaIndex (2,8,9),false,(140021/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[0, 232, 2, 6, 277, 267, 27],⟨areaIndex (0,5,7),true,(9673/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 233, 3, 7, 33, 241, 240],⟨areaIndex (3,4,7),true,(32499/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[227, 237, 240, 242, 39, 38, 281],⟨areaIndex (0,1,8),true,(8867/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[228, 238, 241, 243, 23, 38, 280],⟨areaIndex (0,2,8),true,(34819/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(34819/200000)⟩, ⟨areaIndex (0,1,8),true,(8867/50000)⟩, ⟨areaIndex (3,4,7),true,(32499/250000)⟩,
   ⟨areaIndex (0,5,7),true,(9673/100000)⟩, ⟨areaIndex (2,8,9),false,(140021/250000)⟩, ⟨areaIndex (0,1,7),true,(41859/250000)⟩,
   ⟨areaIndex (2,7,9),true,(6517/50000)⟩, ⟨areaIndex (4,7,9),true,(62981/500000)⟩, ⟨areaIndex (1,2,7),true,(47077/500000)⟩,
   ⟨areaIndex (4,8,9),true,(142893/1000000)⟩, ⟨areaIndex (2,7,8),true,(6313/62500)⟩, ⟨areaIndex (0,8,9),false,(617889/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[229, 239, 242, 244, 278, 38, 3],⟨areaIndex (0,7,8),true,(128923/1000000)⟩⟩, .support 27 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [274, 20] ⟨areaIndex (1,4,9),true,(83593/250000)⟩,
   .regular ⟨.polynomial 28,[7, 280, 263],⟨areaIndex (0,1,3),true,(88359/250000)⟩⟩, .regular ⟨.polynomial 29,[4, 277, 262],⟨areaIndex (0,1,4),true,(18167/50000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 278, 253],⟨areaIndex (0,2,4),true,(72019/200000)⟩⟩, .regular ⟨.polynomial 31,[279, 4, 243],⟨areaIndex (0,4,7),true,(314923/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[267, 20, 8],⟨areaIndex (1,3,4),true,(83009/250000)⟩⟩, .regular ⟨.polynomial 33,[260, 257, 9],⟨areaIndex (2,3,4),true,(78999/250000)⟩⟩,
   .regular ⟨.polynomial 34,[261, 18, 249],⟨areaIndex (2,3,8),true,(8969/31250)⟩⟩, .regular ⟨.polynomial 46,[259, 15, 16],⟨areaIndex (2,4,9),true,(174651/500000)⟩⟩,
   .regular ⟨.polynomial 35,[20, 16, 246],⟨areaIndex (2,8,9),true,(81087/250000)⟩⟩, .regular ⟨.polynomial 1,[297, 284, 7, 24, 245],⟨areaIndex (0,1,9),true,(125951/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(125951/1000000)⟩, ⟨areaIndex (2,8,9),true,(81087/250000)⟩, ⟨areaIndex (2,4,9),true,(174651/500000)⟩,
   ⟨areaIndex (2,3,8),true,(8969/31250)⟩, ⟨areaIndex (2,3,4),true,(78999/250000)⟩, ⟨areaIndex (1,3,4),true,(83009/250000)⟩,
   ⟨areaIndex (0,4,7),true,(314923/1000000)⟩, ⟨areaIndex (0,2,4),true,(72019/200000)⟩, ⟨areaIndex (0,1,4),true,(18167/50000)⟩,
   ⟨areaIndex (0,1,3),true,(88359/250000)⟩, ⟨areaIndex (1,4,9),true,(83593/250000)⟩, ⟨areaIndex (0,7,8),true,(128923/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 37,[295, 285, 0, 288, 31],⟨areaIndex (0,5,9),true,(11403/100000)⟩⟩, .regular ⟨.polynomial 47,[280, 3, 277, 36, 28],⟨areaIndex (1,2,4),true,(104537/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[288, 12, 287, 273, 33],⟨areaIndex (4,8,9),true,(28603/200000)⟩⟩, .regular ⟨.polynomial 5,[288, 251, 284, 0, 26],⟨areaIndex (4,7,9),true,(125981/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[270, 290, 258, 11, 7, 292, 36],⟨areaIndex (2,5,8),true,(38191/250000)⟩⟩, .regular ⟨.polynomial 40,[12, 278, 267, 14, 11, 285, 35],⟨areaIndex (0,2,7),true,(15011/100000)⟩⟩,
   .regular ⟨.polynomial 10,[261, 289, 291, 260, 295, 257, 38],⟨areaIndex (5,8,9),true,(30637/200000)⟩⟩, .regular ⟨.polynomial 12,[1, 297, 272],⟨areaIndex (0,2,3),true,(33611/100000)⟩⟩,
   .regular ⟨.polynomial 16,[269, 3, 259],⟨areaIndex (2,4,5),true,(84691/250000)⟩⟩, .regular ⟨.polynomial 17,[271, 27, 5],⟨areaIndex (2,4,9),true,(349321/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[261, 7, 3],⟨areaIndex (4,5,9),true,(973/2500)⟩⟩, .regular ⟨.polynomial 19,[20],⟨areaIndex (0,3,4),false,(161641/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(161641/250000)⟩, ⟨areaIndex (4,5,9),true,(973/2500)⟩, ⟨areaIndex (2,4,9),true,(349321/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(84691/250000)⟩, ⟨areaIndex (0,2,3),true,(33611/100000)⟩, ⟨areaIndex (5,8,9),true,(30637/200000)⟩,
   ⟨areaIndex (0,2,7),true,(15011/100000)⟩, ⟨areaIndex (2,5,8),true,(38191/250000)⟩, ⟨areaIndex (4,7,9),true,(125981/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(28603/200000)⟩, ⟨areaIndex (1,2,4),true,(104537/1000000)⟩, ⟨areaIndex (0,5,9),true,(11403/100000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 20,[17],⟨areaIndex (0,1,4),false,(166991/250000)⟩⟩, .regular ⟨.polynomial 20,[21],⟨areaIndex (1,3,4),false,(31833/50000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,9),false,(165309/250000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,5),false,(650679/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[5],⟨areaIndex (2,5,9),false,(1527/2500)⟩⟩, .support 48 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [23, 4] ⟨areaIndex (1,4,7),true,(21859/200000)⟩,
   .support 45 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [19, 41] ⟨areaIndex (0,2,9),true,(64221/500000)⟩, .regular ⟨.polynomial 26,[10],⟨areaIndex (2,3,4),false,(165309/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[7, 291, 306, 33, 20, 263],⟨areaIndex (0,8,9),false,(7719/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[8, 292, 307, 34, 15, 41, 283],⟨areaIndex (2,7,8),true,(12639/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 293, 308, 35, 307, 32],⟨areaIndex (4,8,9),true,(143179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[266, 19, 304, 29, 321, 21, 299],⟨areaIndex (1,2,7),true,(94219/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(94219/1000000)⟩, ⟨areaIndex (4,8,9),true,(143179/1000000)⟩, ⟨areaIndex (2,7,8),true,(12639/125000)⟩,
   ⟨areaIndex (0,8,9),false,(7719/12500)⟩, ⟨areaIndex (2,3,4),false,(165309/250000)⟩, ⟨areaIndex (0,2,9),true,(64221/500000)⟩,
   ⟨areaIndex (1,4,7),true,(21859/200000)⟩, ⟨areaIndex (2,5,9),false,(1527/2500)⟩, ⟨areaIndex (2,4,5),false,(650679/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(165309/250000)⟩, ⟨areaIndex (1,3,4),false,(31833/50000)⟩, ⟨areaIndex (0,1,4),false,(166991/250000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 272, 305, 35, 309, 1],⟨areaIndex (4,7,9),true,(126081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 39, 7, 298, 301, 289, 15],⟨areaIndex (2,7,9),true,(65221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 40, 288, 291, 324, 35, 34],⟨areaIndex (0,1,7),true,(167651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[11, 278, 22, 288, 12, 10],⟨areaIndex (2,8,9),false,(559519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[0, 276, 2, 6, 321, 311, 27],⟨areaIndex (0,5,7),true,(121/1250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 277, 3, 7, 33, 285, 284],⟨areaIndex (3,4,7),true,(26013/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[271, 281, 284, 286, 39, 38, 325],⟨areaIndex (0,1,8),true,(177519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[272, 282, 285, 287, 23, 38, 324],⟨areaIndex (0,2,8),true,(174243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[273, 283, 286, 288, 322, 38, 3],⟨areaIndex (0,7,8),true,(128943/1000000)⟩⟩, .support 27 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [318, 20] ⟨areaIndex (1,4,9),true,(334783/1000000)⟩,
   .regular ⟨.polynomial 28,[7, 324, 307],⟨areaIndex (0,1,3),true,(353651/1000000)⟩⟩, .regular ⟨.polynomial 29,[4, 321, 306],⟨areaIndex (0,1,4),true,(363519/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(363519/1000000)⟩, ⟨areaIndex (0,1,3),true,(353651/1000000)⟩, ⟨areaIndex (1,4,9),true,(334783/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(128943/1000000)⟩, ⟨areaIndex (0,2,8),true,(174243/1000000)⟩, ⟨areaIndex (0,1,8),true,(177519/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(26013/200000)⟩, ⟨areaIndex (0,5,7),true,(121/1250)⟩, ⟨areaIndex (2,8,9),false,(559519/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(167651/1000000)⟩, ⟨areaIndex (2,7,9),true,(65221/500000)⟩, ⟨areaIndex (4,7,9),true,(126081/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 30,[4, 322, 297],⟨areaIndex (0,2,4),true,(360243/1000000)⟩⟩, .regular ⟨.polynomial 31,[323, 4, 287],⟨areaIndex (0,4,7),true,(314943/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[311, 20, 8],⟨areaIndex (1,3,4),true,(8309/25000)⟩⟩, .regular ⟨.polynomial 33,[304, 301, 9],⟨areaIndex (2,3,4),true,(63213/200000)⟩⟩,
   .regular ⟨.polynomial 34,[305, 18, 293],⟨areaIndex (2,3,8),true,(35889/125000)⟩⟩, .regular ⟨.polynomial 46,[303, 15, 16],⟨areaIndex (2,4,9),true,(349523/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[20, 16, 290],⟨areaIndex (2,8,9),true,(162277/500000)⟩⟩, .regular ⟨.polynomial 1,[341, 328, 7, 24, 289],⟨areaIndex (0,1,9),true,(5047/40000)⟩⟩,
   .regular ⟨.polynomial 37,[339, 329, 0, 332, 31],⟨areaIndex (0,5,9),true,(7137/62500)⟩⟩, .regular ⟨.polynomial 47,[324, 3, 321, 36, 28],⟨areaIndex (1,2,4),true,(52399/500000)⟩⟩,
   .regular ⟨.polynomial 2,[332, 12, 331, 317, 33],⟨areaIndex (4,8,9),true,(35809/250000)⟩⟩, .regular ⟨.polynomial 5,[332, 295, 328, 0, 26],⟨areaIndex (4,7,9),true,(126089/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(126089/1000000)⟩, ⟨areaIndex (4,8,9),true,(35809/250000)⟩, ⟨areaIndex (1,2,4),true,(52399/500000)⟩,
   ⟨areaIndex (0,5,9),true,(7137/62500)⟩, ⟨areaIndex (0,1,9),true,(5047/40000)⟩, ⟨areaIndex (2,8,9),true,(162277/500000)⟩,
   ⟨areaIndex (2,4,9),true,(349523/1000000)⟩, ⟨areaIndex (2,3,8),true,(35889/125000)⟩, ⟨areaIndex (2,3,4),true,(63213/200000)⟩,
   ⟨areaIndex (1,3,4),true,(8309/25000)⟩, ⟨areaIndex (0,4,7),true,(314943/1000000)⟩, ⟨areaIndex (0,2,4),true,(360243/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 39,[314, 334, 302, 11, 7, 336, 36],⟨areaIndex (2,5,8),true,(30589/200000)⟩⟩, .regular ⟨.polynomial 40,[12, 322, 311, 14, 11, 329, 35],⟨areaIndex (0,2,7),true,(150287/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[305, 333, 335, 304, 339, 301, 38],⟨areaIndex (5,8,9),true,(15333/100000)⟩⟩, .regular ⟨.polynomial 12,[1, 341, 316],⟨areaIndex (0,2,3),true,(336287/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[313, 3, 303],⟨areaIndex (2,4,5),true,(67789/200000)⟩⟩, .regular ⟨.polynomial 17,[315, 27, 5],⟨areaIndex (2,4,9),true,(349531/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[305, 7, 3],⟨areaIndex (4,5,9),true,(194783/500000)⟩⟩, .regular ⟨.polynomial 19,[20],⟨areaIndex (0,3,4),false,(646349/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[17],⟨areaIndex (0,1,4),false,(16691/25000)⟩⟩, .regular ⟨.polynomial 20,[21],⟨areaIndex (1,3,4),false,(636481/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,9),false,(132211/200000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,5),false,(650469/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(650469/1000000)⟩, ⟨areaIndex (2,4,9),false,(132211/200000)⟩, ⟨areaIndex (1,3,4),false,(636481/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(16691/25000)⟩, ⟨areaIndex (0,3,4),false,(646349/1000000)⟩, ⟨areaIndex (4,5,9),true,(194783/500000)⟩,
   ⟨areaIndex (2,4,9),true,(349531/1000000)⟩, ⟨areaIndex (2,4,5),true,(67789/200000)⟩, ⟨areaIndex (0,2,3),true,(336287/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(15333/100000)⟩, ⟨areaIndex (0,2,7),true,(150287/1000000)⟩, ⟨areaIndex (2,5,8),true,(30589/200000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 22,[5],⟨areaIndex (2,5,9),false,(305217/500000)⟩⟩, .support 48 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [23, 4] ⟨areaIndex (1,4,7),true,(109401/1000000)⟩,
   .support 45 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [19, 41] ⟨areaIndex (0,2,9),true,(128641/1000000)⟩, .regular ⟨.polynomial 26,[10],⟨areaIndex (2,3,4),false,(132211/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[7, 335, 350, 33, 20, 307],⟨areaIndex (0,8,9),false,(308681/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[8, 336, 351, 34, 15, 41, 327],⟨areaIndex (2,7,8),true,(101149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 337, 352, 35, 351, 32],⟨areaIndex (4,8,9),true,(71653/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[310, 19, 348, 29, 365, 21, 343],⟨areaIndex (1,2,7),true,(47123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 316, 349, 35, 353, 1],⟨areaIndex (4,7,9),true,(31533/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 39, 7, 342, 345, 333, 15],⟨areaIndex (2,7,9),true,(130483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 40, 332, 335, 368, 35, 34],⟨areaIndex (0,1,7),true,(167727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[11, 322, 22, 332, 12, 10],⟨areaIndex (2,8,9),false,(111861/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(111861/200000)⟩, ⟨areaIndex (0,1,7),true,(167727/1000000)⟩, ⟨areaIndex (2,7,9),true,(130483/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(31533/250000)⟩, ⟨areaIndex (1,2,7),true,(47123/500000)⟩, ⟨areaIndex (4,8,9),true,(71653/500000)⟩,
   ⟨areaIndex (2,7,8),true,(101149/1000000)⟩, ⟨areaIndex (0,8,9),false,(308681/500000)⟩, ⟨areaIndex (2,3,4),false,(132211/200000)⟩,
   ⟨areaIndex (0,2,9),true,(128641/1000000)⟩, ⟨areaIndex (1,4,7),true,(109401/1000000)⟩, ⟨areaIndex (2,5,9),false,(305217/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[0, 320, 2, 6, 365, 355, 27],⟨areaIndex (0,5,7),true,(1513/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 321, 3, 7, 33, 329, 328],⟨areaIndex (3,4,7),true,(13009/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[315, 325, 328, 330, 39, 38, 369],⟨areaIndex (0,1,8),true,(177581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[316, 326, 329, 331, 23, 38, 368],⟨areaIndex (0,2,8),true,(34859/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[317, 327, 330, 332, 366, 38, 3],⟨areaIndex (0,7,8),true,(128951/1000000)⟩⟩, .support 27 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [362, 20] ⟨areaIndex (1,4,9),true,(167479/500000)⟩,
   .regular ⟨.polynomial 28,[7, 368, 351],⟨areaIndex (0,1,3),true,(353727/1000000)⟩⟩, .regular ⟨.polynomial 29,[4, 365, 350],⟨areaIndex (0,1,4),true,(363581/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 366, 341],⟨areaIndex (0,2,4),true,(72059/200000)⟩⟩, .regular ⟨.polynomial 31,[367, 4, 331],⟨areaIndex (0,4,7),true,(314951/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[355, 20, 8],⟨areaIndex (1,3,4),true,(332491/1000000)⟩⟩, .regular ⟨.polynomial 33,[348, 345, 9],⟨areaIndex (2,3,4),true,(31609/100000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(31609/100000)⟩, ⟨areaIndex (1,3,4),true,(332491/1000000)⟩, ⟨areaIndex (0,4,7),true,(314951/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(72059/200000)⟩, ⟨areaIndex (0,1,4),true,(363581/1000000)⟩, ⟨areaIndex (0,1,3),true,(353727/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(167479/500000)⟩, ⟨areaIndex (0,7,8),true,(128951/1000000)⟩, ⟨areaIndex (0,2,8),true,(34859/200000)⟩,
   ⟨areaIndex (0,1,8),true,(177581/1000000)⟩, ⟨areaIndex (3,4,7),true,(13009/100000)⟩, ⟨areaIndex (0,5,7),true,(1513/15625)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 34,[349, 18, 337],⟨areaIndex (2,3,8),true,(287149/1000000)⟩⟩, .regular ⟨.polynomial 46,[347, 15, 16],⟨areaIndex (2,4,9),true,(69923/200000)⟩⟩,
   .regular ⟨.polynomial 35,[20, 16, 334],⟨areaIndex (2,8,9),true,(40579/125000)⟩⟩, .regular ⟨.polynomial 1,[385, 372, 7, 24, 333],⟨areaIndex (0,1,9),true,(63133/500000)⟩⟩,
   .regular ⟨.polynomial 37,[383, 373, 0, 376, 31],⟨areaIndex (0,5,9),true,(5713/50000)⟩⟩, .regular ⟨.polynomial 47,[368, 3, 365, 36, 28],⟨areaIndex (1,2,4),true,(52451/500000)⟩⟩,
   .regular ⟨.polynomial 2,[376, 12, 375, 361, 33],⟨areaIndex (4,8,9),true,(14333/100000)⟩⟩, .regular ⟨.polynomial 5,[376, 339, 372, 0, 26],⟨areaIndex (4,7,9),true,(15767/125000)⟩⟩,
   .regular ⟨.polynomial 39,[358, 378, 346, 11, 7, 380, 36],⟨areaIndex (2,5,8),true,(9563/62500)⟩⟩, .regular ⟨.polynomial 40,[12, 366, 355, 14, 11, 373, 35],⟨areaIndex (0,2,7),true,(150349/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[349, 377, 379, 348, 383, 345, 38],⟨areaIndex (5,8,9),true,(153381/1000000)⟩⟩, .regular ⟨.polynomial 12,[1, 385, 360],⟨areaIndex (0,2,3),true,(336349/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(336349/1000000)⟩, ⟨areaIndex (5,8,9),true,(153381/1000000)⟩, ⟨areaIndex (0,2,7),true,(150349/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(9563/62500)⟩, ⟨areaIndex (4,7,9),true,(15767/125000)⟩, ⟨areaIndex (4,8,9),true,(14333/100000)⟩,
   ⟨areaIndex (1,2,4),true,(52451/500000)⟩, ⟨areaIndex (0,5,9),true,(5713/50000)⟩, ⟨areaIndex (0,1,9),true,(63133/500000)⟩,
   ⟨areaIndex (2,8,9),true,(40579/125000)⟩, ⟨areaIndex (2,4,9),true,(69923/200000)⟩, ⟨areaIndex (2,3,8),true,(287149/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 16,[357, 3, 347],⟨areaIndex (2,4,5),true,(5297/15625)⟩⟩, .regular ⟨.polynomial 17,[359, 27, 5],⟨areaIndex (2,4,9),true,(349619/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[349, 7, 3],⟨areaIndex (4,5,9),true,(389711/1000000)⟩⟩, .regular ⟨.polynomial 19,[20],⟨areaIndex (0,3,4),false,(646273/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[17],⟨areaIndex (0,1,4),false,(667509/1000000)⟩⟩, .regular ⟨.polynomial 20,[21],⟨areaIndex (1,3,4),false,(636419/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,9),false,(10328/15625)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,5),false,(650381/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[5],⟨areaIndex (2,5,9),false,(610289/1000000)⟩⟩, .support 48 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [23, 4] ⟨areaIndex (1,4,7),true,(21889/200000)⟩,
   .support 45 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [19, 41] ⟨areaIndex (0,2,9),true,(64361/500000)⟩, .regular ⟨.polynomial 26,[10],⟨areaIndex (2,3,4),false,(10328/15625)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(10328/15625)⟩, ⟨areaIndex (0,2,9),true,(64361/500000)⟩, ⟨areaIndex (1,4,7),true,(21889/200000)⟩,
   ⟨areaIndex (2,5,9),false,(610289/1000000)⟩, ⟨areaIndex (2,4,5),false,(650381/1000000)⟩, ⟨areaIndex (2,4,9),false,(10328/15625)⟩,
   ⟨areaIndex (1,3,4),false,(636419/1000000)⟩, ⟨areaIndex (0,1,4),false,(667509/1000000)⟩, ⟨areaIndex (0,3,4),false,(646273/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(389711/1000000)⟩, ⟨areaIndex (2,4,9),true,(349619/1000000)⟩, ⟨areaIndex (2,4,5),true,(5297/15625)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[7, 379, 394, 33, 20, 351],⟨areaIndex (0,8,9),false,(617297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[8, 380, 395, 34, 15, 41, 371],⟨areaIndex (2,7,8),true,(101163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[353, 18, 391, 28, 408, 20, 386],⟨areaIndex (1,2,7),true,(94257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[9, 37, 5, 384, 387, 375, 13],⟨areaIndex (2,7,9),true,(130499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[4, 38, 374, 377, 410, 33, 32],⟨areaIndex (0,1,7),true,(167753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[9, 364, 20, 374, 10, 8],⟨areaIndex (2,8,9),false,(22369/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[0, 362, 2, 4, 407, 397, 25],⟨areaIndex (0,5,7),true,(19369/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 363, 3, 5, 31, 371, 370],⟨areaIndex (3,4,7),true,(1301/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[357, 367, 370, 372, 37, 36, 411],⟨areaIndex (0,1,8),true,(177603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[358, 368, 371, 373, 21, 36, 410],⟨areaIndex (0,2,8),true,(174313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[359, 369, 372, 374, 408, 36, 3],⟨areaIndex (0,7,8),true,(25791/200000)⟩⟩, .support 27 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [404, 18] ⟨areaIndex (1,4,9),true,(83757/250000)⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(83757/250000)⟩, ⟨areaIndex (0,7,8),true,(25791/200000)⟩, ⟨areaIndex (0,2,8),true,(174313/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(177603/1000000)⟩, ⟨areaIndex (3,4,7),true,(1301/10000)⟩, ⟨areaIndex (0,5,7),true,(19369/200000)⟩,
   ⟨areaIndex (2,8,9),false,(22369/40000)⟩, ⟨areaIndex (0,1,7),true,(167753/1000000)⟩, ⟨areaIndex (2,7,9),true,(130499/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(94257/1000000)⟩, ⟨areaIndex (2,7,8),true,(101163/1000000)⟩, ⟨areaIndex (0,8,9),false,(617297/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 28,[7, 410, 393],⟨areaIndex (0,1,3),true,(353753/1000000)⟩⟩, .regular ⟨.polynomial 29,[4, 407, 392],⟨areaIndex (0,1,4),true,(363603/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 408, 383],⟨areaIndex (0,2,4),true,(360313/1000000)⟩⟩, .regular ⟨.polynomial 31,[409, 4, 373],⟨areaIndex (0,4,7),true,(62991/200000)⟩⟩,
   .regular ⟨.polynomial 49,[397, 18, 8],⟨areaIndex (1,3,4),true,(66509/200000)⟩⟩, .regular ⟨.polynomial 34,[390, 15, 378],⟨areaIndex (2,3,8),true,(287163/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[424, 411, 4, 19, 372],⟨areaIndex (0,1,9),true,(63151/500000)⟩⟩, .regular ⟨.polynomial 37,[422, 412, 0, 415, 26],⟨areaIndex (0,5,9),true,(114287/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[414, 8, 413, 399, 27],⟨areaIndex (4,8,9),true,(17921/125000)⟩⟩, .regular ⟨.polynomial 5,[414, 377, 410, 0, 20],⟨areaIndex (4,7,9),true,(25231/200000)⟩⟩,
   .regular ⟨.polynomial 39,[396, 416, 384, 7, 4, 418, 30],⟨areaIndex (2,5,8),true,(153031/1000000)⟩⟩, .regular ⟨.polynomial 40,[8, 404, 393, 10, 7, 411, 29],⟨areaIndex (0,2,7),true,(15037/100000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(15037/100000)⟩, ⟨areaIndex (2,5,8),true,(153031/1000000)⟩, ⟨areaIndex (4,7,9),true,(25231/200000)⟩,
   ⟨areaIndex (4,8,9),true,(17921/125000)⟩, ⟨areaIndex (0,5,9),true,(114287/1000000)⟩, ⟨areaIndex (0,1,9),true,(63151/500000)⟩,
   ⟨areaIndex (2,3,8),true,(287163/1000000)⟩, ⟨areaIndex (1,3,4),true,(66509/200000)⟩, ⟨areaIndex (0,4,7),true,(62991/200000)⟩,
   ⟨areaIndex (0,2,4),true,(360313/1000000)⟩, ⟨areaIndex (0,1,4),true,(363603/1000000)⟩, ⟨areaIndex (0,1,3),true,(353753/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 10,[387, 415, 417, 386, 421, 383, 32],⟨areaIndex (5,8,9),true,(153399/1000000)⟩⟩, .regular ⟨.polynomial 16,[394, 2, 384],⟨areaIndex (2,4,5),true,(339031/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[396, 22, 4],⟨areaIndex (2,4,9),true,(174827/500000)⟩⟩, .regular ⟨.polynomial 18,[386, 6, 2],⟨areaIndex (4,5,9),true,(389767/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[11],⟨areaIndex (0,1,4),false,(133491/200000)⟩⟩, .regular ⟨.polynomial 20,[15],⟨areaIndex (1,3,4),false,(636397/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,9),false,(660969/1000000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(325173/500000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (2,5,9),false,(610233/1000000)⟩⟩, .support 48 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [17, 4] ⟨areaIndex (1,4,7),true,(109463/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 413, 428, 25, 15, 385],⟨areaIndex (0,8,9),false,(617271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[6, 414, 429, 26, 11, 32, 405],⟨areaIndex (2,7,8),true,(6323/62500)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(6323/62500)⟩, ⟨areaIndex (0,8,9),false,(617271/1000000)⟩, ⟨areaIndex (1,4,7),true,(109463/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(610233/1000000)⟩, ⟨areaIndex (2,4,5),false,(325173/500000)⟩, ⟨areaIndex (2,4,9),false,(660969/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(636397/1000000)⟩, ⟨areaIndex (0,1,4),false,(133491/200000)⟩, ⟨areaIndex (4,5,9),true,(389767/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(174827/500000)⟩, ⟨areaIndex (2,4,5),true,(339031/1000000)⟩, ⟨areaIndex (5,8,9),true,(153399/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[7, 415, 430, 27, 429, 24],⟨areaIndex (4,8,9),true,(143379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[2, 393, 426, 26, 430, 0],⟨areaIndex (4,7,9),true,(63081/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[8, 30, 4, 419, 422, 410, 11],⟨areaIndex (2,7,9),true,(65253/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[7, 398, 16, 408, 8, 6],⟨areaIndex (2,8,9),false,(111839/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[0, 396, 1, 4, 441, 431, 20],⟨areaIndex (0,5,7),true,(96851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[390, 400, 403, 405, 439, 25, 0],⟨areaIndex (0,7,8),true,(32239/250000)⟩⟩,
   .regular ⟨.polynomial 31,[436, 0, 400],⟨areaIndex (0,4,7),true,(78739/250000)⟩⟩, .regular ⟨.polynomial 46,[413, 4, 5],⟨areaIndex (2,4,9),true,(87417/250000)⟩⟩,
   .regular ⟨.polynomial 47,[431, 0, 428, 18, 11],⟨areaIndex (1,2,4),true,(52479/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[396, 7, 434, 2, 451, 0, 429],⟨areaIndex (1,2,7),true,(94263/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(94263/1000000)⟩, ⟨areaIndex (1,2,4),true,(52479/500000)⟩, ⟨areaIndex (2,4,9),true,(87417/250000)⟩,
   ⟨areaIndex (0,4,7),true,(78739/250000)⟩, ⟨areaIndex (0,7,8),true,(32239/250000)⟩, ⟨areaIndex (0,5,7),true,(96851/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(111839/200000)⟩, ⟨areaIndex (2,7,9),true,(65253/500000)⟩, ⟨areaIndex (4,7,9),true,(63081/500000)⟩,
   ⟨areaIndex (4,8,9),true,(143379/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(94263/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hsub : exported.all (state32.contains) = true := by decide +kernel
  intro e he
  exact hb33 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpmmpStage0
