module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmpmpmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpmmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((249829/1000000),(907/1000)), ((121491/1000000),(807987/1000000)), ((21133/200000),(95181/125000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(157/250))]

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
   Bracket.fact (5,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,4,7) false, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,1,9),false,(32787234487/40000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (32787234487/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (4,5,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (4,5,9) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨4,5,7,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨9,0,2,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨9,4,5,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 4 2 5 8 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 7 0 1 4 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 3 5 0 1 4 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 3 5 0 2 4 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 4 9 0 3 5 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 9 0 3 5 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,1,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,2,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,4,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,5,7,9)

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

def terms24 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-1023/1000),[(1,3,5)]), ((-1023/1000),[(1,5,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,1,3) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,1,4) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,2,4) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,4,7) 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (2,3,4) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,4,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (2,8,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (4,5,7) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (5,8,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨9,0,3,4,5⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 1 3 0 2 4 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 4 7 1 2 5 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 5 8 0 1 4 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 5 8 0 2 4 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 7 9 1 2 3 5

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (1,3,4,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (1,4,5,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (1,4,7,9)

def clause53 : Clause := [(relation53.index facts true).getD []]

def terms54 : SignedPoly := [((1),[(2,8,9),(5,8,9)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,5,9)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms55 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation56 : Relation := .fan (0,3,4) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (0,8,9) 7

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (1,3,4) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (1,4,9) 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨4,0,1,2,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨5,1,2,4,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 0 8 1 2 4 9

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 1 3 2 4 5 7

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 1 5 0 2 4 9

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 2 7 0 3 5 8

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 4 7 0 1 2 9

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 4 8 0 1 2 9

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 5 8 1 2 4 9

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 7 8 1 2 5 9

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 7 9 1 2 4 5

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (0,3,7,9)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (0,7,8,9)

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (1,3,5,7)

def clause78 : Clause := [(relation78.index facts true).getD []]

def terms79 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause79 : Clause := [(terms79.index facts).getD []]

theorem clause79_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause79).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms79 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms79,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms80 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause80 : Clause := [(terms80.index facts).getD []]

theorem clause80_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause80).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms80 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms80,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms81 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause81 : Clause := [(terms81.index facts).getD []]

theorem clause81_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause81).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms81 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms81,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation82 : Relation := .fan (1,3,5) 7

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .fan (1,4,5) 8

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .fan (2,4,5) 8

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .fan (3,4,5) 8

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨2,1,5,7,9⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨4,2,5,8,9⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .six 1 3 2 4 5 9

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .six 1 3 2 4 7 9

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .six 2 4 5 7 8 9

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .six 2 7 1 3 4 5

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .six 2 7 1 4 5 9

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .six 3 7 0 1 2 9

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .six 4 8 1 2 5 9

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .six 5 7 0 1 4 8

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .six 7 9 2 4 5 8

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .six 8 9 1 3 4 7

def clause99 : Clause := [(relation99.index facts true).getD []]

def terms100 : SignedPoly := [((1),[(0,5,9),(2,5,9)]), ((1023/1000),[(0,5,9)]), ((1023/1000),[(0,2,5)])]

def clause100 : Clause := [(terms100.index facts).getD []]

theorem clause100_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause100).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms100 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms100,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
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
   clause24_holds S hbox hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   clause54_holds S hs,
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   clause79_holds S hs,
   clause80_holds S hs,
   clause81_holds S hs,
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   clause100_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 11, 9],⟨areaIndex (4,5,7),false,(10298/15625)⟩⟩, .regular ⟨.polynomial 1,[1, 15, 11],⟨areaIndex (5,8,9),false,(10298/15625)⟩⟩,
   .regular ⟨.polynomial 2,[59, 47, 57, 53, 7],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 3,[17, 14, 16, 15, 2],⟨areaIndex (4,8,9),true,(111051/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 27, 49, 40, 6],⟨areaIndex (0,2,9),true,(1628/15625)⟩⟩, .regular ⟨.polynomial 5,[0, 18, 47, 28, 8],⟨areaIndex (2,5,9),true,(111637/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[19, 13, 2, 15, 4],⟨areaIndex (4,7,9),true,(56799/500000)⟩⟩, .regular ⟨.polynomial 7,[15, 60, 28, 55, 1, 53, 10],⟨areaIndex (2,5,8),true,(64859/500000)⟩⟩,
   .regular ⟨.polynomial 8,[63, 30, 53, 46, 5, 33, 10],⟨areaIndex (0,2,7),true,(111857/1000000)⟩⟩, .regular ⟨.polynomial 9,[64, 26, 40, 59, 55, 43, 10],⟨areaIndex (0,1,8),true,(125473/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[63, 27, 34, 60, 56, 38, 11],⟨areaIndex (0,2,8),true,(125473/1000000)⟩⟩, .regular ⟨.polynomial 11,[61, 4, 55, 29, 60, 24, 14],⟨areaIndex (3,5,7),true,(47581/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(47581/500000)⟩, ⟨areaIndex (0,2,8),true,(125473/1000000)⟩, ⟨areaIndex (0,1,8),true,(125473/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(111857/1000000)⟩, ⟨areaIndex (2,5,8),true,(64859/500000)⟩, ⟨areaIndex (4,7,9),true,(56799/500000)⟩,
   ⟨areaIndex (2,5,9),true,(111637/1000000)⟩, ⟨areaIndex (0,2,9),true,(1628/15625)⟩, ⟨areaIndex (4,8,9),true,(111051/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(25661/250000)⟩, ⟨areaIndex (5,8,9),false,(10298/15625)⟩, ⟨areaIndex (4,5,7),false,(10298/15625)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[62, 8, 29, 57, 55, 30, 12],⟨areaIndex (0,3,8),true,(9883/100000)⟩⟩, .regular ⟨.polynomial 13,[3, 59, 44],⟨areaIndex (0,1,4),true,(311473/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 60, 38],⟨areaIndex (0,2,4),true,(311473/1000000)⟩⟩, .regular ⟨.polynomial 15,[2, 61, 34],⟨areaIndex (0,3,4),true,(28483/100000)⟩⟩,
   .regular ⟨.polynomial 16,[40, 8, 30],⟨areaIndex (2,4,5),true,(157859/500000)⟩⟩, .regular ⟨.polynomial 17,[42, 39, 10],⟨areaIndex (2,4,9),true,(149799/500000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 33, 27],⟨areaIndex (3,5,9),true,(140581/500000)⟩⟩, .regular ⟨.polynomial 19,[3],⟨areaIndex (0,1,3),false,(71517/100000)⟩⟩,
   .regular ⟨.polynomial 20,[55],⟨areaIndex (0,1,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 20,[7],⟨areaIndex (1,3,4),false,(688527/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,9),false,(342141/500000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,5),false,(350201/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(350201/500000)⟩, ⟨areaIndex (2,4,9),false,(342141/500000)⟩, ⟨areaIndex (1,3,4),false,(688527/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(71517/100000)⟩, ⟨areaIndex (3,5,9),true,(140581/500000)⟩,
   ⟨areaIndex (2,4,9),true,(149799/500000)⟩, ⟨areaIndex (2,4,5),true,(157859/500000)⟩, ⟨areaIndex (0,3,4),true,(28483/100000)⟩,
   ⟨areaIndex (0,2,4),true,(311473/1000000)⟩, ⟨areaIndex (0,1,4),true,(311473/1000000)⟩, ⟨areaIndex (0,3,8),true,(9883/100000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[37],⟨areaIndex (2,5,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 23,[43],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[46],⟨areaIndex (3,5,9),false,(601137/1000000)⟩⟩, .support 25 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [61, 0] ⟨areaIndex (1,5,9),true,(85767/500000)⟩,
   .regular ⟨.polynomial 26,[48],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 27,[12],⟨areaIndex (2,3,4),false,(342141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[9, 61, 76, 20, 27, 33],⟨areaIndex (0,8,9),false,(159961/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[10, 62, 77, 21, 11, 9],⟨areaIndex (1,3,8),false,(309143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[11, 63, 78, 22, 84, 71, 8],⟨areaIndex (2,5,8),false,(19829/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[12, 64, 79, 23, 24, 71, 58],⟨areaIndex (2,7,8),true,(11929/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,5,9, true⟩,[13, 65, 80, 24, 76, 6, 8],⟨areaIndex (5,8,9),false,(274977/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[39, 50, 75, 84, 78, 52, 43],⟨areaIndex (5,7,8),true,(4599/40000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(4599/40000)⟩, ⟨areaIndex (5,8,9),false,(274977/500000)⟩, ⟨areaIndex (2,7,8),true,(11929/125000)⟩,
   ⟨areaIndex (2,5,8),false,(19829/40000)⟩, ⟨areaIndex (1,3,8),false,(309143/500000)⟩, ⟨areaIndex (0,8,9),false,(159961/250000)⟩,
   ⟨areaIndex (2,3,4),false,(342141/500000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (1,5,9),true,(85767/500000)⟩,
   ⟨areaIndex (3,5,9),false,(601137/1000000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,5,9),false,(153/500)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[5, 43, 76, 77, 20, 55, 54],⟨areaIndex (3,4,7),true,(60441/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[5, 53, 67, 70, 73, 63, 58],⟨areaIndex (2,7,9),true,(120977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 1, 63, 65, 95, 94, 24],⟨areaIndex (0,1,7),true,(147971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 2, 64, 66, 76, 71, 70],⟨areaIndex (1,7,8),true,(118279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[16, 54, 32, 64, 17, 15],⟨areaIndex (2,8,9),false,(271597/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[17, 55, 33, 65, 23, 54],⟨areaIndex (4,8,9),true,(13193/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 49, 4, 8, 71, 61, 60],⟨areaIndex (3,4,7),true,(31211/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[44, 57, 60, 62, 92, 90, 87],⟨areaIndex (0,7,8),true,(61309/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[18, 52, 2, 58, 30, 98, 41],⟨areaIndex (0,1,8),true,(21447/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[19, 53, 3, 59, 30, 97, 40],⟨areaIndex (0,2,8),true,(171759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,4,9, true⟩,[11, 53, 55, 10, 59, 4],⟨areaIndex (4,7,9),true,(34917/250000)⟩⟩, .regular ⟨.polynomial 28,[8, 96, 80],⟨areaIndex (0,1,3),true,(333971/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(333971/1000000)⟩, ⟨areaIndex (4,7,9),true,(34917/250000)⟩, ⟨areaIndex (0,2,8),true,(171759/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(21447/125000)⟩, ⟨areaIndex (0,7,8),true,(61309/500000)⟩, ⟨areaIndex (3,4,7),true,(31211/250000)⟩,
   ⟨areaIndex (4,8,9),true,(13193/100000)⟩, ⟨areaIndex (2,8,9),false,(271597/500000)⟩, ⟨areaIndex (1,7,8),true,(118279/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(147971/1000000)⟩, ⟨areaIndex (2,7,9),true,(120977/1000000)⟩, ⟨areaIndex (3,4,7),true,(60441/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[3, 94, 79],⟨areaIndex (0,1,4),true,(44697/125000)⟩⟩, .regular ⟨.polynomial 30,[3, 95, 73],⟨areaIndex (0,2,4),true,(357759/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[96, 6, 62],⟨areaIndex (0,4,7),true,(154309/500000)⟩⟩, .regular ⟨.polynomial 32,[78, 76, 8],⟨areaIndex (2,3,4),true,(77711/250000)⟩⟩,
   .regular ⟨.polynomial 33,[77, 14, 5],⟨areaIndex (2,4,9),true,(70729/200000)⟩⟩, .regular ⟨.polynomial 34,[19, 15, 60],⟨areaIndex (2,8,9),true,(309409/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[68, 66, 18],⟨areaIndex (4,5,7),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 0,[29, 8, 64],⟨areaIndex (4,5,7),false,(554469/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[20, 65, 63],⟨areaIndex (5,8,9),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 2,[114, 102, 8, 52, 62],⟨areaIndex (0,1,9),true,(115473/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[97, 84, 94, 86, 33],⟨areaIndex (1,2,3),true,(30937/200000)⟩⟩, .regular ⟨.polynomial 38,[98, 6, 95, 42, 34],⟨areaIndex (1,2,4),true,(203433/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(203433/1000000)⟩, ⟨areaIndex (1,2,3),true,(30937/200000)⟩, ⟨areaIndex (0,1,9),true,(115473/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(12039/40000)⟩, ⟨areaIndex (4,5,7),false,(554469/1000000)⟩, ⟨areaIndex (4,5,7),true,(12039/40000)⟩,
   ⟨areaIndex (2,8,9),true,(309409/1000000)⟩, ⟨areaIndex (2,4,9),true,(70729/200000)⟩, ⟨areaIndex (2,3,4),true,(77711/250000)⟩,
   ⟨areaIndex (0,4,7),true,(154309/500000)⟩, ⟨areaIndex (0,2,4),true,(357759/1000000)⟩, ⟨areaIndex (0,1,4),true,(44697/125000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[63, 36, 108, 7, 73],⟨areaIndex (0,2,4),false,(420433/500000)⟩⟩, .regular ⟨.polynomial 3,[75, 14, 74, 73, 5],⟨areaIndex (4,8,9),true,(139829/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[114, 79, 105, 90, 29],⟨areaIndex (0,3,5),true,(95483/1000000)⟩⟩, .regular ⟨.polynomial 41,[115, 76, 111, 57, 39],⟨areaIndex (0,5,9),true,(106973/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 11, 109, 100, 66],⟨areaIndex (0,2,9),true,(14729/125000)⟩⟩, .regular ⟨.polynomial 5,[68, 40, 1, 12, 78],⟨areaIndex (0,2,9),false,(166781/500000)⟩⟩,
   .regular ⟨.polynomial 42,[69, 39, 2, 84, 79],⟨areaIndex (0,3,9),false,(748033/1000000)⟩⟩, .regular ⟨.polynomial 43,[112, 76, 3, 20, 41],⟨areaIndex (0,7,9),true,(6311/62500)⟩⟩,
   .regular ⟨.polynomial 44,[104, 49, 40, 94, 43],⟨areaIndex (1,3,9),true,(8599/62500)⟩⟩, .regular ⟨.polynomial 45,[105, 82, 41, 16, 44],⟨areaIndex (1,4,9),true,(409163/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[83, 77, 8, 79, 35],⟨areaIndex (4,7,9),true,(35251/250000)⟩⟩, .regular ⟨.polynomial 46,[21, 104, 96, 23, 20, 12, 49],⟨areaIndex (0,2,7),true,(81383/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(81383/500000)⟩, ⟨areaIndex (4,7,9),true,(35251/250000)⟩, ⟨areaIndex (1,4,9),true,(409163/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(8599/62500)⟩, ⟨areaIndex (0,7,9),true,(6311/62500)⟩, ⟨areaIndex (0,3,9),false,(748033/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(166781/500000)⟩, ⟨areaIndex (0,2,9),true,(14729/125000)⟩, ⟨areaIndex (0,5,9),true,(106973/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(95483/1000000)⟩, ⟨areaIndex (4,8,9),true,(139829/1000000)⟩, ⟨areaIndex (0,2,4),false,(420433/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[111, 1, 44, 97, 108, 17, 47],⟨areaIndex (1,4,7),true,(186459/1000000)⟩⟩, .regular ⟨.polynomial 11,[10, 2, 117, 91, 122, 86, 76],⟨areaIndex (3,5,7),true,(19691/200000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 12, 91, 119, 117, 92, 48],⟨areaIndex (0,3,8),true,(21989/200000)⟩⟩, .regular ⟨.polynomial 48,[26, 18, 5, 118, 17, 89, 78],⟨areaIndex (1,5,8),true,(177713/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[26, 19, 23, 119, 11, 90, 79],⟨areaIndex (2,5,8),true,(172159/1000000)⟩⟩, .regular ⟨.polynomial 50,[18, 86, 111, 39, 116, 92, 48],⟨areaIndex (1,7,9),true,(101743/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[3, 124, 97],⟨areaIndex (0,3,4),true,(59189/200000)⟩⟩, .regular ⟨.polynomial 51,[112, 6, 36],⟨areaIndex (1,3,4),true,(404303/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[111, 4, 94],⟨areaIndex (1,4,5),true,(363713/1000000)⟩⟩, .regular ⟨.polynomial 53,[8, 3, 10],⟨areaIndex (1,4,9),true,(214603/500000)⟩⟩,
   .regular ⟨.polynomial 16,[106, 5, 96],⟨areaIndex (2,4,5),true,(358159/1000000)⟩⟩, .regular ⟨.polynomial 17,[108, 45, 12],⟨areaIndex (2,4,9),true,(354981/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(354981/1000000)⟩, ⟨areaIndex (2,4,5),true,(358159/1000000)⟩, ⟨areaIndex (1,4,9),true,(214603/500000)⟩,
   ⟨areaIndex (1,4,5),true,(363713/1000000)⟩, ⟨areaIndex (1,3,4),true,(404303/1000000)⟩, ⟨areaIndex (0,3,4),true,(59189/200000)⟩,
   ⟨areaIndex (1,7,9),true,(101743/1000000)⟩, ⟨areaIndex (2,5,8),true,(172159/1000000)⟩, ⟨areaIndex (1,5,8),true,(177713/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(21989/200000)⟩, ⟨areaIndex (3,5,7),true,(19691/200000)⟩, ⟨areaIndex (1,4,7),true,(186459/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 18,[10, 99, 93],⟨areaIndex (3,5,9),true,(56891/200000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (0,1,4),false,(595697/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[37],⟨areaIndex (1,3,4),false,(80303/125000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,9),false,(641841/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(645019/1000000)⟩⟩, .support 54 ⟨areaIndex (2,8,9), areaIndex (5,8,9), areaIndex (2,5,9), (1023/1000)⟩ [35, 54] ⟨areaIndex (2,5,9),true,(143073/1000000)⟩,
   .regular ⟨.polynomial 55,[31],⟨areaIndex (1,2,5),true,(30937/200000)⟩⟩, .regular ⟨.polynomial 27,[8],⟨areaIndex (2,3,4),false,(641841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[6, 123, 138, 47, 34, 95],⟨areaIndex (0,8,9),false,(587297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[7, 124, 139, 48, 99, 95],⟨areaIndex (1,8,9),false,(743037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[8, 125, 140, 49, 146, 3, 5],⟨areaIndex (2,5,8),false,(404951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[9, 126, 141, 50, 23, 133, 120],⟨areaIndex (2,7,8),true,(103891/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(103891/1000000)⟩, ⟨areaIndex (2,5,8),false,(404951/1000000)⟩, ⟨areaIndex (1,8,9),false,(743037/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(587297/1000000)⟩, ⟨areaIndex (2,3,4),false,(641841/1000000)⟩, ⟨areaIndex (1,2,5),true,(30937/200000)⟩,
   ⟨areaIndex (2,5,9),true,(143073/1000000)⟩, ⟨areaIndex (2,4,5),false,(645019/1000000)⟩, ⟨areaIndex (2,4,9),false,(641841/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(80303/125000)⟩, ⟨areaIndex (0,1,4),false,(595697/1000000)⟩, ⟨areaIndex (3,5,9),true,(56891/200000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[10, 127, 142, 51, 17, 16],⟨areaIndex (3,4,8),true,(54661/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[11, 128, 143, 52, 142, 15],⟨areaIndex (4,8,9),true,(87677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,5,9, true⟩,[12, 129, 144, 53, 34, 70, 72],⟨areaIndex (5,8,9),false,(248941/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[32, 114, 31, 148, 142, 116, 42],⟨areaIndex (5,7,8),true,(14857/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[7, 107, 32, 56, 152, 5, 75],⟨areaIndex (2,5,7),false,(1909/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[8, 108, 33, 57, 22, 4, 119],⟨areaIndex (3,4,7),true,(127943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,9, false⟩,[15, 0, 29, 135, 33, 20],⟨areaIndex (1,7,9),true,(51033/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[16, 1, 30, 136, 139, 129, 19],⟨areaIndex (2,7,9),true,(5237/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[106, 33, 1, 31, 158, 152, 40],⟨areaIndex (0,5,7),true,(95913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[11, 112, 2, 65, 25, 8, 123],⟨areaIndex (3,4,7),true,(26841/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[14, 0, 131, 133, 163, 58, 57],⟨areaIndex (0,1,7),true,(166251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[15, 1, 132, 134, 16, 141, 26],⟨areaIndex (1,5,7),true,(22283/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(22283/100000)⟩, ⟨areaIndex (0,1,7),true,(166251/1000000)⟩, ⟨areaIndex (3,4,7),true,(26841/200000)⟩,
   ⟨areaIndex (0,5,7),true,(95913/1000000)⟩, ⟨areaIndex (2,7,9),true,(5237/40000)⟩, ⟨areaIndex (1,7,9),true,(51033/500000)⟩,
   ⟨areaIndex (3,4,7),true,(127943/1000000)⟩, ⟨areaIndex (2,5,7),false,(1909/6250)⟩, ⟨areaIndex (5,7,8),true,(14857/125000)⟩,
   ⟨areaIndex (5,8,9),false,(248941/500000)⟩, ⟨areaIndex (4,8,9),true,(87677/500000)⟩, ⟨areaIndex (3,4,8),true,(54661/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[19, 122, 31, 132, 20, 83],⟨areaIndex (2,8,9),false,(250439/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 116, 5, 13, 57, 12, 127],⟨areaIndex (3,4,7),true,(68857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[111, 124, 127, 13, 159, 59, 5],⟨areaIndex (0,7,8),true,(127879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[112, 125, 128, 14, 52, 51, 20],⟨areaIndex (1,2,8),true,(162447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,9, false⟩,[86, 121, 41, 57, 157, 48],⟨areaIndex (0,7,9),true,(50579/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[87, 56, 15, 127, 64, 167, 55],⟨areaIndex (0,1,8),true,(9841/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[88, 57, 16, 128, 64, 166, 49],⟨areaIndex (0,2,8),true,(12323/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[89, 58, 17, 129, 26, 31],⟨areaIndex (2,4,8),false,(70059/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[17, 123, 125, 16, 25, 4, 152],⟨areaIndex (1,2,7),true,(58747/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,4,9, true⟩,[18, 124, 126, 17, 130, 19],⟨areaIndex (4,7,9),true,(162387/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 167, 151],⟨areaIndex (0,1,3),true,(352251/1000000)⟩⟩, .regular ⟨.polynomial 29,[5, 165, 150],⟨areaIndex (0,1,4),true,(19141/50000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(19141/50000)⟩, ⟨areaIndex (0,1,3),true,(352251/1000000)⟩, ⟨areaIndex (4,7,9),true,(162387/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(58747/500000)⟩, ⟨areaIndex (2,4,8),false,(70059/250000)⟩, ⟨areaIndex (0,2,8),true,(12323/62500)⟩,
   ⟨areaIndex (0,1,8),true,(9841/50000)⟩, ⟨areaIndex (0,7,9),true,(50579/500000)⟩, ⟨areaIndex (1,2,8),true,(162447/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(127879/1000000)⟩, ⟨areaIndex (3,4,7),true,(68857/500000)⟩, ⟨areaIndex (2,8,9),false,(250439/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 30,[5, 166, 144],⟨areaIndex (0,2,4),true,(5987/15625)⟩⟩, .regular ⟨.polynomial 56,[46, 167, 24],⟨areaIndex (0,3,4),true,(312267/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[168, 11, 134],⟨areaIndex (0,4,7),true,(313879/1000000)⟩⟩, .regular ⟨.polynomial 57,[12, 10, 130],⟨areaIndex (0,8,9),true,(322037/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[157, 51, 14],⟨areaIndex (1,3,4),true,(417173/1000000)⟩⟩, .regular ⟨.polynomial 58,[38, 158, 15],⟨areaIndex (1,4,7),false,(41171/100000)⟩⟩,
   .regular ⟨.polynomial 59,[53, 23, 8],⟨areaIndex (1,4,9),true,(14091/31250)⟩⟩, .regular ⟨.polynomial 33,[152, 23, 9],⟨areaIndex (2,4,9),true,(48289/125000)⟩⟩,
   .regular ⟨.polynomial 34,[32, 24, 135],⟨areaIndex (2,8,9),true,(40977/125000)⟩⟩, .regular ⟨.polynomial 35,[143, 141, 29],⟨areaIndex (4,5,7),true,(38107/125000)⟩⟩,
   .regular ⟨.polynomial 36,[30, 139, 137],⟨areaIndex (5,8,9),true,(38107/125000)⟩⟩, .regular ⟨.polynomial 2,[188, 176, 11, 66, 70],⟨areaIndex (0,1,9),true,(130401/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(130401/1000000)⟩, ⟨areaIndex (5,8,9),true,(38107/125000)⟩, ⟨areaIndex (4,5,7),true,(38107/125000)⟩,
   ⟨areaIndex (2,8,9),true,(40977/125000)⟩, ⟨areaIndex (2,4,9),true,(48289/125000)⟩, ⟨areaIndex (1,4,9),true,(14091/31250)⟩,
   ⟨areaIndex (1,4,7),false,(41171/100000)⟩, ⟨areaIndex (1,3,4),true,(417173/1000000)⟩, ⟨areaIndex (0,8,9),true,(322037/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(313879/1000000)⟩, ⟨areaIndex (0,3,4),true,(312267/1000000)⟩, ⟨areaIndex (0,2,4),true,(5987/15625)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 60,[186, 177, 0, 180, 46],⟨areaIndex (0,5,9),true,(25741/200000)⟩⟩, .regular ⟨.polynomial 37,[42, 159, 169, 161, 108],⟨areaIndex (1,2,3),true,(21679/125000)⟩⟩,
   .regular ⟨.polynomial 38,[43, 6, 170, 51, 109],⟨areaIndex (1,2,4),true,(60827/200000)⟩⟩, .regular ⟨.polynomial 61,[14, 166, 181, 0, 49],⟨areaIndex (2,4,8),true,(107301/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[16, 8, 181, 1, 138],⟨areaIndex (0,2,4),true,(401381/1000000)⟩⟩, .regular ⟨.polynomial 63,[15, 168, 183, 12, 51],⟨areaIndex (3,4,8),true,(113879/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[184, 11, 183, 169, 52],⟨areaIndex (4,8,9),true,(178743/1000000)⟩⟩, .regular ⟨.polynomial 39,[142, 50, 187, 11, 152],⟨areaIndex (0,2,4),false,(766251/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[5, 153, 59, 12, 51],⟨areaIndex (1,4,9),true,(545063/1000000)⟩⟩, .regular ⟨.polynomial 65,[6, 154, 60, 13, 143],⟨areaIndex (2,4,5),true,(49141/125000)⟩⟩,
   .regular ⟨.polynomial 40,[194, 159, 185, 170, 47],⟨areaIndex (0,3,5),true,(116887/1000000)⟩⟩, .regular ⟨.polynomial 66,[52, 156, 62, 53, 54],⟨areaIndex (1,5,9),true,(247107/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(247107/1000000)⟩, ⟨areaIndex (0,3,5),true,(116887/1000000)⟩, ⟨areaIndex (2,4,5),true,(49141/125000)⟩,
   ⟨areaIndex (1,4,9),true,(545063/1000000)⟩, ⟨areaIndex (0,2,4),false,(766251/1000000)⟩, ⟨areaIndex (4,8,9),true,(178743/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(113879/1000000)⟩, ⟨areaIndex (0,2,4),true,(401381/1000000)⟩, ⟨areaIndex (2,4,8),true,(107301/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(60827/200000)⟩, ⟨areaIndex (1,2,3),true,(21679/125000)⟩, ⟨areaIndex (0,5,9),true,(25741/200000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 4,[12, 16, 189, 180, 146],⟨areaIndex (0,2,9),true,(128499/1000000)⟩⟩, .regular ⟨.polynomial 4,[79, 147, 190, 181, 17],⟨areaIndex (0,1,9),false,(302559/500000)⟩⟩,
   .regular ⟨.polynomial 43,[191, 155, 13, 28, 120],⟨areaIndex (0,7,9),true,(108547/1000000)⟩⟩, .regular ⟨.polynomial 44,[183, 62, 3, 173, 122],⟨areaIndex (1,3,9),true,(161553/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[150, 123, 184, 161, 20],⟨areaIndex (1,5,9),false,(541313/1000000)⟩⟩, .regular ⟨.polynomial 6,[162, 156, 10, 158, 50],⟨areaIndex (4,7,9),true,(8151/50000)⟩⟩,
   .regular ⟨.polynomial 67,[15, 26, 22, 36, 186, 196, 152],⟨areaIndex (0,2,8),true,(204209/1000000)⟩⟩, .regular ⟨.polynomial 46,[14, 184, 176, 32, 28, 17, 64],⟨areaIndex (0,2,7),true,(38767/200000)⟩⟩,
   .regular ⟨.polynomial 68,[10, 185, 22, 18, 177, 186, 65],⟨areaIndex (2,5,7),true,(49857/250000)⟩⟩, .regular ⟨.polynomial 69,[25, 207, 198, 62, 8, 72, 13],⟨areaIndex (1,5,9),true,(12399/50000)⟩⟩,
   .regular ⟨.polynomial 70,[11, 58, 171, 2, 197, 181, 53],⟨areaIndex (0,3,8),true,(31773/250000)⟩⟩, .regular ⟨.polynomial 71,[212, 5, 191, 32, 23, 180, 29],⟨areaIndex (0,2,9),true,(137181/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(137181/1000000)⟩, ⟨areaIndex (0,3,8),true,(31773/250000)⟩, ⟨areaIndex (1,5,9),true,(12399/50000)⟩,
   ⟨areaIndex (2,5,7),true,(49857/250000)⟩, ⟨areaIndex (0,2,7),true,(38767/200000)⟩, ⟨areaIndex (0,2,8),true,(204209/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(8151/50000)⟩, ⟨areaIndex (1,5,9),false,(541313/1000000)⟩, ⟨areaIndex (1,3,9),true,(161553/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(108547/1000000)⟩, ⟨areaIndex (0,1,9),false,(302559/500000)⟩, ⟨areaIndex (0,2,9),true,(128499/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 47,[65, 6, 2, 181, 192, 26, 30],⟨areaIndex (2,5,9),true,(186127/1000000)⟩⟩, .regular ⟨.polynomial 47,[66, 7, 3, 182, 193, 27, 132],⟨areaIndex (1,4,7),true,(125213/500000)⟩⟩,
   .regular ⟨.polynomial 72,[215, 19, 194, 204, 2, 189, 42],⟨areaIndex (0,1,9),true,(67853/500000)⟩⟩, .regular ⟨.polynomial 11,[16, 9, 54, 177, 208, 172, 162],⟨areaIndex (3,5,7),true,(26279/250000)⟩⟩,
   .regular ⟨.polynomial 48,[40, 29, 19, 203, 1, 174, 163],⟨areaIndex (1,5,8),true,(51133/250000)⟩⟩, .regular ⟨.polynomial 73,[26, 30, 33, 0, 197, 175, 163],⟨areaIndex (2,5,8),true,(100849/500000)⟩⟩,
   .regular ⟨.polynomial 74,[71, 169, 8, 66, 198, 62, 137],⟨areaIndex (1,7,8),true,(167327/1000000)⟩⟩, .regular ⟨.polynomial 75,[28, 172, 82, 59, 72, 13, 74],⟨areaIndex (1,7,9),true,(156771/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 210, 28],⟨areaIndex (0,2,4),true,(40451/100000)⟩⟩, .regular ⟨.polynomial 15,[10, 211, 27],⟨areaIndex (0,3,4),true,(333971/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[215, 19, 181],⟨areaIndex (0,3,9),true,(294547/1000000)⟩⟩, .regular ⟨.polynomial 77,[56, 20, 174],⟨areaIndex (0,8,9),true,(164713/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(164713/500000)⟩, ⟨areaIndex (0,3,9),true,(294547/1000000)⟩, ⟨areaIndex (0,3,4),true,(333971/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(40451/100000)⟩, ⟨areaIndex (1,7,9),true,(156771/1000000)⟩, ⟨areaIndex (1,7,8),true,(167327/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(100849/500000)⟩, ⟨areaIndex (1,5,8),true,(51133/250000)⟩, ⟨areaIndex (3,5,7),true,(26279/250000)⟩,
   ⟨areaIndex (0,1,9),true,(67853/500000)⟩, ⟨areaIndex (1,4,7),true,(125213/500000)⟩, ⟨areaIndex (2,5,9),true,(186127/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 51,[201, 10, 58],⟨areaIndex (1,3,4),true,(24057/50000)⟩⟩, .regular ⟨.polynomial 78,[202, 61, 9],⟨areaIndex (1,3,5),true,(210473/500000)⟩⟩,
   .regular ⟨.polynomial 52,[201, 9, 184],⟨areaIndex (1,4,5),true,(97633/250000)⟩⟩, .regular ⟨.polynomial 53,[13, 7, 21],⟨areaIndex (1,4,9),true,(570217/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[36, 10, 186],⟨areaIndex (2,4,5),true,(401999/1000000)⟩⟩, .regular ⟨.polynomial 17,[198, 69, 23],⟨areaIndex (2,4,9),true,(77389/200000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (0,1,4),false,(25943/50000)⟩⟩, .regular ⟨.polynomial 20,[55],⟨areaIndex (1,3,4),false,(30859/50000)⟩⟩,
   .regular ⟨.polynomial 21,[3],⟨areaIndex (2,4,9),false,(598001/1000000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (2,4,5),false,(122611/200000)⟩⟩,
   .support 79 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [49, 85] ⟨areaIndex (0,2,9),true,(139619/1000000)⟩, .regular ⟨.polynomial 55,[45],⟨areaIndex (1,2,5),true,(21679/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(21679/125000)⟩, ⟨areaIndex (0,2,9),true,(139619/1000000)⟩, ⟨areaIndex (2,4,5),false,(122611/200000)⟩,
   ⟨areaIndex (2,4,9),false,(598001/1000000)⟩, ⟨areaIndex (1,3,4),false,(30859/50000)⟩, ⟨areaIndex (0,1,4),false,(25943/50000)⟩,
   ⟨areaIndex (2,4,9),true,(77389/200000)⟩, ⟨areaIndex (2,4,5),true,(401999/1000000)⟩, ⟨areaIndex (1,4,9),true,(570217/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(97633/250000)⟩, ⟨areaIndex (1,3,5),true,(210473/500000)⟩, ⟨areaIndex (1,3,4),true,(24057/50000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 27,[7],⟨areaIndex (2,3,4),false,(598001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[6, 212, 227, 67, 22, 184],⟨areaIndex (0,8,9),false,(33769/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[7, 213, 228, 68, 36, 184],⟨areaIndex (1,8,9),false,(682177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[8, 214, 229, 69, 18, 48],⟨areaIndex (2,4,8),true,(15877/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[9, 215, 230, 70, 236, 4, 6],⟨areaIndex (2,5,8),false,(172767/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[10, 216, 231, 71, 33, 68, 210],⟨areaIndex (2,7,8),true,(115463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[11, 217, 232, 72, 20, 17],⟨areaIndex (3,4,8),true,(146099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[12, 218, 233, 73, 20, 39, 205],⟨areaIndex (3,8,9),true,(35353/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,7, true⟩,[13, 219, 234, 74, 65, 30],⟨areaIndex (4,7,8),true,(20229/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[14, 220, 235, 75, 234, 17],⟨areaIndex (4,8,9),true,(226597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,5,9, true⟩,[15, 221, 236, 76, 57, 36, 164],⟨areaIndex (5,8,9),false,(437449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,4,5, false⟩,[194, 1, 23, 237, 239, 204],⟨areaIndex (4,5,8),true,(3891/40000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(3891/40000)⟩, ⟨areaIndex (5,8,9),false,(437449/1000000)⟩, ⟨areaIndex (4,8,9),true,(226597/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(20229/200000)⟩, ⟨areaIndex (3,8,9),true,(35353/250000)⟩, ⟨areaIndex (3,4,8),true,(146099/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(115463/1000000)⟩, ⟨areaIndex (2,5,8),false,(172767/500000)⟩, ⟨areaIndex (2,4,8),true,(15877/125000)⟩,
   ⟨areaIndex (1,8,9),false,(682177/1000000)⟩, ⟨areaIndex (0,8,9),false,(33769/62500)⟩, ⟨areaIndex (2,3,4),false,(598001/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[10, 199, 45, 81, 244, 7, 167],⟨areaIndex (2,5,7),false,(52139/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[11, 200, 46, 82, 27, 6, 211],⟨areaIndex (3,4,7),true,(18143/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[12, 201, 47, 83, 239, 4],⟨areaIndex (4,7,9),true,(82489/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[19, 1, 37, 228, 231, 221, 21],⟨areaIndex (2,7,9),true,(137293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[198, 1, 32, 38, 250, 244, 63],⟨areaIndex (0,5,7),true,(51499/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[14, 204, 33, 34, 28, 10, 215],⟨areaIndex (3,4,7),true,(158117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[17, 0, 223, 225, 18, 28, 27],⟨areaIndex (1,5,7),true,(245687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,9, true⟩,[21, 7, 37, 15, 235, 201, 50],⟨areaIndex (1,8,9),false,(664513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[22, 8, 38, 16, 23, 175],⟨areaIndex (2,8,9),false,(442617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[0, 208, 5, 15, 36, 247, 246],⟨areaIndex (0,4,7),true,(9851/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,5,8, true⟩,[1, 209, 6, 16, 40, 71],⟨areaIndex (5,7,8),true,(24381/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[204, 11, 220, 16, 252, 1, 6],⟨areaIndex (0,7,8),true,(16361/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(16361/125000)⟩, ⟨areaIndex (5,7,8),true,(24381/200000)⟩, ⟨areaIndex (0,4,7),true,(9851/31250)⟩,
   ⟨areaIndex (2,8,9),false,(442617/1000000)⟩, ⟨areaIndex (1,8,9),false,(664513/1000000)⟩, ⟨areaIndex (1,5,7),true,(245687/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(158117/1000000)⟩, ⟨areaIndex (0,5,7),true,(51499/500000)⟩, ⟨areaIndex (2,7,9),true,(137293/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(82489/500000)⟩, ⟨areaIndex (3,4,7),true,(18143/125000)⟩, ⟨areaIndex (2,5,7),false,(52139/200000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[178, 73, 14, 12, 84, 258, 45],⟨areaIndex (0,1,8),true,(52631/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[179, 74, 15, 13, 27, 31],⟨areaIndex (2,4,8),false,(6301/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,4,9, true⟩,[15, 213, 215, 3, 219, 16],⟨areaIndex (4,7,9),true,(39143/200000)⟩⟩, .regular ⟨.polynomial 80,[18, 214],⟨areaIndex (0,4,9),true,(140199/200000)⟩⟩,
   .regular ⟨.polynomial 81,[19, 215],⟨areaIndex (4,5,9),true,(140199/200000)⟩⟩, .regular ⟨.polynomial 29,[4, 255, 240],⟨areaIndex (0,1,4),true,(99131/250000)⟩⟩,
   .regular ⟨.polynomial 56,[55, 256, 23],⟨areaIndex (0,3,4),true,(366191/1000000)⟩⟩, .regular ⟨.polynomial 31,[257, 7, 22],⟨areaIndex (0,4,7),true,(325033/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[36, 245, 14],⟨areaIndex (1,4,7),false,(366063/1000000)⟩⟩, .regular ⟨.polynomial 82,[246, 14, 53],⟨areaIndex (1,3,5),true,(443803/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[245, 53, 22],⟨areaIndex (1,4,5),true,(394807/1000000)⟩⟩, .regular ⟨.polynomial 59,[57, 51, 8],⟨areaIndex (1,4,9),true,(18841/31250)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(18841/31250)⟩, ⟨areaIndex (1,4,5),true,(394807/1000000)⟩, ⟨areaIndex (1,3,5),true,(443803/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(366063/1000000)⟩, ⟨areaIndex (0,4,7),true,(325033/1000000)⟩, ⟨areaIndex (0,3,4),true,(366191/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(99131/250000)⟩, ⟨areaIndex (4,5,9),true,(140199/200000)⟩, ⟨areaIndex (0,4,9),true,(140199/200000)⟩,
   ⟨areaIndex (4,7,9),true,(39143/200000)⟩, ⟨areaIndex (2,4,8),false,(6301/25000)⟩, ⟨areaIndex (0,1,8),true,(52631/250000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 32,[243, 241, 18],⟨areaIndex (2,3,4),true,(344117/1000000)⟩⟩, .regular ⟨.polynomial 84,[33, 55, 25],⟨areaIndex (2,4,5),true,(425989/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[243, 22, 11],⟨areaIndex (2,4,9),true,(53251/125000)⟩⟩, .regular ⟨.polynomial 85,[32, 236, 27],⟨areaIndex (3,4,5),true,(168187/500000)⟩⟩,
   .regular ⟨.polynomial 35,[28, 31, 17],⟨areaIndex (4,5,7),true,(12813/40000)⟩⟩, .regular ⟨.polynomial 36,[18, 230, 228],⟨areaIndex (5,8,9),true,(61581/200000)⟩⟩,
   .regular ⟨.polynomial 2,[279, 14, 12, 43, 82],⟨areaIndex (0,1,9),true,(15733/100000)⟩⟩, .regular ⟨.polynomial 60,[277, 15, 0, 271, 48],⟨areaIndex (0,5,9),true,(30769/200000)⟩⟩,
   .regular ⟨.polynomial 37,[44, 250, 260, 252, 199],⟨areaIndex (1,2,3),true,(17913/100000)⟩⟩, .regular ⟨.polynomial 38,[45, 6, 261, 7, 200],⟨areaIndex (1,2,4),true,(92729/250000)⟩⟩,
   .regular ⟨.polynomial 86,[46, 30, 262, 73, 201],⟨areaIndex (1,2,7),true,(17303/125000)⟩⟩, .regular ⟨.polynomial 87,[17, 10, 16, 1, 51],⟨areaIndex (0,2,4),true,(220581/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(220581/500000)⟩, ⟨areaIndex (1,2,7),true,(17303/125000)⟩, ⟨areaIndex (1,2,4),true,(92729/250000)⟩,
   ⟨areaIndex (1,2,3),true,(17913/100000)⟩, ⟨areaIndex (0,5,9),true,(30769/200000)⟩, ⟨areaIndex (0,1,9),true,(15733/100000)⟩,
   ⟨areaIndex (5,8,9),true,(61581/200000)⟩, ⟨areaIndex (4,5,7),true,(12813/40000)⟩, ⟨areaIndex (3,4,5),true,(168187/500000)⟩,
   ⟨areaIndex (2,4,9),true,(53251/125000)⟩, ⟨areaIndex (2,4,5),true,(425989/1000000)⟩, ⟨areaIndex (2,3,4),true,(344117/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 61,[0, 259, 274, 2, 53],⟨areaIndex (2,4,8),true,(36389/250000)⟩⟩, .regular ⟨.polynomial 64,[275, 13, 21, 260, 54],⟨areaIndex (4,8,9),true,(233711/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[278, 0, 276, 21, 233],⟨areaIndex (4,5,8),true,(49383/500000)⟩⟩, .regular ⟨.polynomial 65,[5, 22, 16, 12, 233],⟨areaIndex (2,4,5),true,(59851/125000)⟩⟩,
   .regular ⟨.polynomial 89,[3, 23, 13, 1, 54],⟨areaIndex (4,8,9),true,(235067/1000000)⟩⟩, .regular ⟨.polynomial 66,[53, 24, 18, 76, 55],⟨areaIndex (1,5,9),true,(12727/40000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 15, 26, 270, 236],⟨areaIndex (0,2,9),true,(73921/500000)⟩⟩, .regular ⟨.polynomial 45,[237, 210, 271, 26, 16],⟨areaIndex (1,5,9),false,(97869/200000)⟩⟩,
   .regular ⟨.polynomial 6,[27, 243, 3, 245, 45],⟨areaIndex (4,7,9),true,(199003/1000000)⟩⟩, .regular ⟨.polynomial 68,[44, 61, 5, 270, 262, 23, 12],⟨areaIndex (4,5,7),false,(41921/100000)⟩⟩,
   .regular ⟨.polynomial 68,[6, 271, 17, 13, 263, 24, 45],⟨areaIndex (1,3,4),true,(274617/500000)⟩⟩, .regular ⟨.polynomial 90,[30, 14, 20, 25, 214, 63, 61],⟨areaIndex (1,3,9),true,(102581/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(102581/500000)⟩, ⟨areaIndex (1,3,4),true,(274617/500000)⟩, ⟨areaIndex (4,5,7),false,(41921/100000)⟩,
   ⟨areaIndex (4,7,9),true,(199003/1000000)⟩, ⟨areaIndex (1,5,9),false,(97869/200000)⟩, ⟨areaIndex (0,2,9),true,(73921/500000)⟩,
   ⟨areaIndex (1,5,9),true,(12727/40000)⟩, ⟨areaIndex (4,8,9),true,(235067/1000000)⟩, ⟨areaIndex (2,4,5),true,(59851/125000)⟩,
   ⟨areaIndex (4,5,8),true,(49383/500000)⟩, ⟨areaIndex (4,8,9),true,(233711/1000000)⟩, ⟨areaIndex (2,4,8),true,(36389/250000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 91,[265, 0, 3, 15, 21, 273, 64],⟨areaIndex (2,7,9),true,(76433/500000)⟩⟩, .regular ⟨.polynomial 92,[248, 9, 19, 266, 250, 12, 64],⟨areaIndex (5,7,8),true,(18123/125000)⟩⟩,
   .regular ⟨.polynomial 93,[66, 49, 22, 15, 28, 267, 27],⟨areaIndex (2,3,7),false,(185053/1000000)⟩⟩, .regular ⟨.polynomial 94,[28, 2, 34, 16, 9, 268, 50],⟨areaIndex (1,4,9),true,(358613/500000)⟩⟩,
   .regular ⟨.polynomial 95,[301, 259, 280, 293, 9, 277, 1],⟨areaIndex (0,1,9),true,(6711/40000)⟩⟩, .regular ⟨.polynomial 71,[302, 8, 281, 33, 0, 270, 32],⟨areaIndex (0,2,9),true,(175757/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[66, 9, 12, 271, 282, 25, 33],⟨areaIndex (2,5,9),true,(16031/62500)⟩⟩, .regular ⟨.polynomial 47,[67, 10, 13, 272, 283, 26, 222],⟨areaIndex (1,4,7),true,(306843/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[305, 15, 284, 294, 2, 279, 42],⟨areaIndex (0,1,9),true,(37181/200000)⟩⟩, .regular ⟨.polynomial 96,[69, 16, 2, 280, 285, 18, 13],⟨areaIndex (2,4,8),true,(150829/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[40, 8, 281, 53, 296, 51, 12],⟨areaIndex (0,1,8),true,(53623/250000)⟩⟩, .regular ⟨.polynomial 48,[41, 29, 7, 294, 2, 20, 254],⟨areaIndex (1,5,8),true,(117683/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(117683/500000)⟩, ⟨areaIndex (0,1,8),true,(53623/250000)⟩, ⟨areaIndex (2,4,8),true,(150829/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(37181/200000)⟩, ⟨areaIndex (1,4,7),true,(306843/1000000)⟩, ⟨areaIndex (2,5,9),true,(16031/62500)⟩,
   ⟨areaIndex (0,2,9),true,(175757/1000000)⟩, ⟨areaIndex (0,1,9),true,(6711/40000)⟩, ⟨areaIndex (1,4,9),true,(358613/500000)⟩,
   ⟨areaIndex (2,3,7),false,(185053/1000000)⟩, ⟨areaIndex (5,7,8),true,(18123/125000)⟩, ⟨areaIndex (2,7,9),true,(76433/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 73,[26, 30, 33, 0, 288, 21, 254],⟨areaIndex (2,5,8),true,(250093/1000000)⟩⟩, .regular ⟨.polynomial 98,[21, 260, 22, 12, 3, 262, 68],⟨areaIndex (4,7,9),true,(5329/25000)⟩⟩,
   .regular ⟨.polynomial 99,[15, 261, 6, 66, 287, 21, 54],⟨areaIndex (3,4,7),true,(87531/500000)⟩⟩, .regular ⟨.polynomial 51,[288, 7, 0],⟨areaIndex (1,3,4),true,(114981/200000)⟩⟩,
   .regular ⟨.polynomial 17,[281, 15, 2],⟨areaIndex (2,4,9),true,(229513/500000)⟩⟩, .regular ⟨.polynomial 20,[1],⟨areaIndex (0,1,4),false,(85019/200000)⟩⟩,
   .regular ⟨.polynomial 21,[1],⟨areaIndex (2,4,5),false,(270487/500000)⟩⟩, .regular ⟨.polynomial 22,[50],⟨areaIndex (2,5,9),false,(59801/200000)⟩⟩,
   .support 100 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [36, 0] ⟨areaIndex (0,2,5),true,(54439/500000)⟩, .regular ⟨.polynomial 55,[36],⟨areaIndex (1,2,5),true,(17913/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[4, 293, 308, 11, 1, 0, 3],⟨areaIndex (2,5,8),false,(241263/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(241263/1000000)⟩, ⟨areaIndex (1,2,5),true,(17913/100000)⟩, ⟨areaIndex (0,2,5),true,(54439/500000)⟩,
   ⟨areaIndex (2,5,9),false,(59801/200000)⟩, ⟨areaIndex (2,4,5),false,(270487/500000)⟩, ⟨areaIndex (0,1,4),false,(85019/200000)⟩,
   ⟨areaIndex (2,4,9),true,(229513/500000)⟩, ⟨areaIndex (1,3,4),true,(114981/200000)⟩, ⟨areaIndex (3,4,7),true,(87531/500000)⟩,
   ⟨areaIndex (4,7,9),true,(5329/25000)⟩, ⟨areaIndex (2,5,8),true,(250093/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 10) (u := 0)
    (index := areaIndex (2,5,8)) (low := (250093/1000000))
    (high := (241263/1000000)) hb22
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpmmpmStage0
