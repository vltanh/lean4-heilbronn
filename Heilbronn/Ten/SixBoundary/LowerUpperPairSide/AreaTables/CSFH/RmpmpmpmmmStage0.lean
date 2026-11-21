module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmpmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpmmmStage0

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
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (3,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,7,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 3 4 7 8 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 4 0 2 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 7 0 1 4 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 5 1 2 4 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 5 1 4 7 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 3 8 0 4 5 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 4 8 0 1 3 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 8 1 3 4 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 8 9 1 3 4 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,1,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,2,3,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,2,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,3,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,2,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,3,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,4,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (1,7,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (2,3,4,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,3,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (2,4,5,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def terms30 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[(0,1,3),(1,3,8)]), ((-1023/1000),[(0,1,3)]), ((1023/1000),[(0,1,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 8) (e := 3) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,1,3) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,2,4) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,4,7) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (0,8,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (1,2,4) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,3,4) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,3,4) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,4,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (2,8,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 0 4 2 3 5 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 0 8 1 2 4 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 2 4 0 1 3 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 2 4 1 3 7 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 3 7 0 1 4 5

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (3,4,5,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def terms56 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation57 : Relation := .fan (0,3,4) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 0 7 1 2 4 9

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 2 4 0 3 5 8

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 3 7 1 2 4 9

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 5 8 0 1 3 4

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 5 8 0 2 3 4

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .fan (1,3,5) 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (1,3,5,7)

def clause67 : Clause := [(relation67.index facts true).getD []]

def terms68 : SignedPoly := [((-1),[(0,1,7),(0,7,9)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,9)])]

def clause68 : Clause := [(terms68.index facts).getD []]

theorem clause68_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause68).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms68 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms68,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation69 : Relation := .plucker ⟨0,1,4,5,7⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (0,4,7,8)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 0 3 1 4 7 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   clause30_holds S hbox hs,
   clause31_holds S hbox hs,
   clause32_holds S hbox hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   clause56_holds S hs,
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   clause68_holds S hs,
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 30, 17],⟨areaIndex (1,3,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 1,[3, 31, 10],⟨areaIndex (1,8,9),false,(141661/200000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 16, 13],⟨areaIndex (3,4,8),false,(79607/200000)⟩⟩, .regular ⟨.polynomial 3,[57, 32, 55, 39, 8],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩,
   .regular ⟨.polynomial 4,[42, 36, 40, 39, 6],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 5,[38, 34, 37, 36, 9],⟨areaIndex (1,7,9),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[41, 28, 36, 34, 11],⟨areaIndex (3,4,8),true,(116627/1000000)⟩⟩, .regular ⟨.polynomial 7,[37, 28, 36, 29, 12],⟨areaIndex (4,8,9),true,(116627/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[35, 19, 32, 22, 9],⟨areaIndex (2,5,8),true,(13833/125000)⟩⟩, .regular ⟨.polynomial 9,[5, 30, 53, 45, 11],⟨areaIndex (0,2,9),true,(102073/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[20, 42, 18, 45, 2, 43, 9],⟨areaIndex (4,7,9),true,(23729/200000)⟩⟩, .regular ⟨.polynomial 11,[29, 63, 50, 49, 1, 41, 13],⟨areaIndex (0,2,8),true,(130629/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(130629/1000000)⟩, ⟨areaIndex (4,7,9),true,(23729/200000)⟩, ⟨areaIndex (0,2,9),true,(102073/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(13833/125000)⟩, ⟨areaIndex (4,8,9),true,(116627/1000000)⟩, ⟨areaIndex (3,4,8),true,(116627/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(101183/1000000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (0,1,9),true,(47927/500000)⟩,
   ⟨areaIndex (3,4,8),false,(79607/200000)⟩, ⟨areaIndex (1,8,9),false,(141661/200000)⟩, ⟨areaIndex (1,3,8),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[64, 31, 56, 49, 8, 35, 14],⟨areaIndex (0,2,7),true,(93129/1000000)⟩⟩, .regular ⟨.polynomial 13,[51, 27, 35, 47, 43, 40, 14],⟨areaIndex (1,2,8),true,(176901/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[45, 28, 24, 48, 44, 29, 15],⟨areaIndex (1,7,8),true,(125473/1000000)⟩⟩, .regular ⟨.polynomial 15,[62, 27, 57, 8, 59, 29, 15],⟨areaIndex (0,3,8),true,(99443/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[69, 26, 49, 61, 65, 46, 13],⟨areaIndex (0,1,7),true,(54323/500000)⟩⟩, .regular ⟨.polynomial 17,[52, 25, 33, 2, 49, 27, 19],⟨areaIndex (3,7,8),true,(94889/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[53, 26, 49, 30, 51, 10, 16],⟨areaIndex (3,4,7),true,(143067/1000000)⟩⟩, .regular ⟨.polynomial 19,[2, 68, 52],⟨areaIndex (0,1,3),true,(147323/500000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 69, 46],⟨areaIndex (0,2,3),true,(279129/1000000)⟩⟩, .regular ⟨.polynomial 21,[9, 66, 43],⟨areaIndex (0,2,4),true,(316629/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 67, 15],⟨areaIndex (0,3,4),true,(30907/100000)⟩⟩, .regular ⟨.polynomial 23,[9, 53, 45],⟨areaIndex (1,2,4),true,(362901/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(362901/1000000)⟩, ⟨areaIndex (0,3,4),true,(30907/100000)⟩, ⟨areaIndex (0,2,4),true,(316629/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(279129/1000000)⟩, ⟨areaIndex (0,1,3),true,(147323/500000)⟩, ⟨areaIndex (3,4,7),true,(143067/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(94889/1000000)⟩, ⟨areaIndex (0,1,7),true,(54323/500000)⟩, ⟨areaIndex (0,3,8),true,(99443/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(125473/1000000)⟩, ⟨areaIndex (1,2,8),true,(176901/1000000)⟩, ⟨areaIndex (0,2,7),true,(93129/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[28, 54, 17],⟨areaIndex (1,3,8),false,(342339/500000)⟩⟩, .regular ⟨.polynomial 25,[55, 10, 35],⟨areaIndex (1,4,7),true,(311473/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[11, 20, 34],⟨areaIndex (1,8,9),true,(39957/125000)⟩⟩, .regular ⟨.polynomial 27,[53, 50, 8],⟨areaIndex (2,3,4),true,(329067/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[54, 48, 10],⟨areaIndex (2,3,8),true,(280889/1000000)⟩⟩, .regular ⟨.polynomial 29,[51, 20, 40],⟨areaIndex (2,4,5),true,(37083/125000)⟩⟩,
   .regular ⟨.polynomial 30,[7],⟨areaIndex (0,1,3),false,(69093/100000)⟩⟩, .regular ⟨.polynomial 30,[11],⟨areaIndex (0,3,4),false,(352677/500000)⟩⟩,
   .regular ⟨.polynomial 31,[67],⟨areaIndex (0,1,4),false,(153/500)⟩⟩, .regular ⟨.polynomial 32,[49],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩,
   .support 33 ⟨areaIndex (0,1,3), areaIndex (1,3,8), areaIndex (0,1,8), (1023/1000)⟩ [14, 9] ⟨areaIndex (0,1,8),true,(24361/250000)⟩, .regular ⟨.polynomial 34,[5],⟨areaIndex (2,3,4),false,(87917/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(87917/125000)⟩, ⟨areaIndex (0,1,8),true,(24361/250000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,3,4),false,(352677/500000)⟩, ⟨areaIndex (0,1,3),false,(69093/100000)⟩,
   ⟨areaIndex (2,4,5),true,(37083/125000)⟩, ⟨areaIndex (2,3,8),true,(280889/1000000)⟩, ⟨areaIndex (2,3,4),true,(329067/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(39957/125000)⟩, ⟨areaIndex (1,4,7),true,(311473/1000000)⟩, ⟨areaIndex (1,3,8),false,(342339/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[5, 69, 85, 19, 3, 4],⟨areaIndex (0,4,7),false,(556659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[0, 47, 78, 82, 85, 53, 50],⟨areaIndex (3,8,9),true,(62037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[1, 48, 79, 83, 82, 27],⟨areaIndex (4,8,9),true,(135767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[46, 28, 79, 85, 93, 15, 75],⟨areaIndex (1,2,7),true,(121519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[47, 1, 79, 85, 94, 16, 76],⟨areaIndex (1,2,8),true,(178557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,1,3, true⟩,[46, 63, 71, 0, 36, 45],⟨areaIndex (1,3,8),false,(166947/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[47, 64, 72, 1, 48, 6],⟨areaIndex (2,3,8),false,(617913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[48, 65, 73, 2, 78, 15],⟨areaIndex (3,4,8),true,(30657/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,9, false⟩,[48, 25, 18, 77, 76, 73],⟨areaIndex (1,7,9),true,(1307/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[3, 27, 30, 78, 81, 70, 63],⟨areaIndex (2,7,9),true,(118903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[48, 7, 19, 76, 50, 78],⟨areaIndex (1,3,8),false,(655867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[49, 8, 20, 77, 49],⟨areaIndex (1,8,9),false,(332769/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(332769/500000)⟩, ⟨areaIndex (1,3,8),false,(655867/1000000)⟩, ⟨areaIndex (2,7,9),true,(118903/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(1307/12500)⟩, ⟨areaIndex (3,4,8),true,(30657/250000)⟩, ⟨areaIndex (2,3,8),false,(617913/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(166947/250000)⟩, ⟨areaIndex (1,2,8),true,(178557/1000000)⟩, ⟨areaIndex (1,2,7),true,(121519/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(135767/1000000)⟩, ⟨areaIndex (3,8,9),true,(62037/500000)⟩, ⟨areaIndex (0,4,7),false,(556659/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[0, 56, 3, 33, 83, 4, 64],⟨areaIndex (3,4,7),true,(45409/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[6, 31, 69, 75, 103, 29, 14],⟨areaIndex (0,1,7),true,(124017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[51, 61, 64, 6, 30, 102, 101],⟨areaIndex (0,1,8),true,(127131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[52, 62, 65, 7, 30, 29, 101],⟨areaIndex (0,2,8),true,(19781/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[53, 63, 66, 8, 101, 98, 95],⟨areaIndex (0,7,8),true,(61309/500000)⟩⟩, .regular ⟨.polynomial 35,[35, 63],⟨areaIndex (1,3,4),true,(694739/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 103, 87],⟨areaIndex (0,1,3),true,(310017/1000000)⟩⟩, .regular ⟨.polynomial 37,[3, 100, 77],⟨areaIndex (0,2,4),true,(43031/125000)⟩⟩,
   .regular ⟨.polynomial 38,[101, 3, 66],⟨areaIndex (0,4,7),true,(154309/500000)⟩⟩, .regular ⟨.polynomial 39,[4, 97, 65],⟨areaIndex (0,8,9),true,(154309/500000)⟩⟩,
   .regular ⟨.polynomial 40,[17, 88, 80],⟨areaIndex (1,2,4),true,(364557/1000000)⟩⟩, .regular ⟨.polynomial 41,[63, 92, 10],⟨areaIndex (1,4,7),false,(619669/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(619669/1000000)⟩, ⟨areaIndex (1,2,4),true,(364557/1000000)⟩, ⟨areaIndex (0,8,9),true,(154309/500000)⟩,
   ⟨areaIndex (0,4,7),true,(154309/500000)⟩, ⟨areaIndex (0,2,4),true,(43031/125000)⟩, ⟨areaIndex (0,1,3),true,(310017/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(694739/1000000)⟩, ⟨areaIndex (0,7,8),true,(61309/500000)⟩, ⟨areaIndex (0,2,8),true,(19781/125000)⟩,
   ⟨areaIndex (0,1,8),true,(127131/1000000)⟩, ⟨areaIndex (0,1,7),true,(124017/1000000)⟩, ⟨areaIndex (3,4,7),true,(45409/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 42,[86, 83, 11],⟨areaIndex (2,3,4),true,(91909/250000)⟩⟩, .regular ⟨.polynomial 43,[84, 15, 50],⟨areaIndex (2,4,9),true,(82637/250000)⟩⟩,
   .regular ⟨.polynomial 44,[82, 16, 70],⟨areaIndex (2,8,9),true,(304903/1000000)⟩⟩, .regular ⟨.polynomial 2,[19, 77, 74],⟨areaIndex (3,4,5),true,(77157/250000)⟩⟩,
   .regular ⟨.polynomial 45,[118, 111, 115, 8, 31],⟨areaIndex (0,2,5),true,(132889/1000000)⟩⟩, .regular ⟨.polynomial 46,[116, 109, 61, 112, 32],⟨areaIndex (0,5,9),true,(240053/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 98, 102, 12, 68],⟨areaIndex (1,2,3),true,(110157/1000000)⟩⟩, .regular ⟨.polynomial 47,[0, 83, 13, 92, 31],⟨areaIndex (1,3,9),true,(26607/250000)⟩⟩,
   .regular ⟨.polynomial 48,[120, 4, 115, 14, 36],⟨areaIndex (1,4,5),true,(137847/1000000)⟩⟩, .regular ⟨.polynomial 49,[15, 79, 99, 20, 9],⟨areaIndex (3,4,8),true,(65763/500000)⟩⟩,
   .regular ⟨.polynomial 50,[97, 115, 84, 14, 41, 117, 38],⟨areaIndex (2,5,8),true,(137267/1000000)⟩⟩, .regular ⟨.polynomial 51,[12, 13, 9, 20, 107, 116, 73],⟨areaIndex (0,2,8),true,(91233/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(91233/500000)⟩, ⟨areaIndex (2,5,8),true,(137267/1000000)⟩, ⟨areaIndex (3,4,8),true,(65763/500000)⟩,
   ⟨areaIndex (1,4,5),true,(137847/1000000)⟩, ⟨areaIndex (1,3,9),true,(26607/250000)⟩, ⟨areaIndex (1,2,3),true,(110157/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(240053/1000000)⟩, ⟨areaIndex (0,2,5),true,(132889/1000000)⟩, ⟨areaIndex (3,4,5),true,(77157/250000)⟩,
   ⟨areaIndex (2,8,9),true,(304903/1000000)⟩, ⟨areaIndex (2,4,9),true,(82637/250000)⟩, ⟨areaIndex (2,3,4),true,(91909/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 10,[82, 4, 80, 18, 33, 105, 25],⟨areaIndex (4,7,9),true,(66427/500000)⟩⟩, .regular ⟨.polynomial 52,[18, 96, 106, 17, 122, 14, 37],⟨areaIndex (0,1,7),true,(26943/200000)⟩⟩,
   .regular ⟨.polynomial 53,[107, 12, 87, 15, 6, 97, 38],⟨areaIndex (1,7,9),true,(1656/15625)⟩⟩, .regular ⟨.polynomial 12,[127, 29, 119, 35, 71, 98, 77],⟨areaIndex (0,2,7),true,(59161/500000)⟩⟩,
   .regular ⟨.polynomial 13,[17, 90, 98, 110, 106, 103, 77],⟨areaIndex (1,2,8),true,(7621/40000)⟩⟩, .regular ⟨.polynomial 14,[51, 91, 87, 111, 107, 92, 78],⟨areaIndex (1,7,8),true,(32661/250000)⟩⟩,
   .regular ⟨.polynomial 54,[9, 127, 125, 111, 129, 29, 45],⟨areaIndex (3,5,7),true,(62681/500000)⟩⟩, .regular ⟨.polynomial 15,[126, 41, 13, 9, 123, 93, 45],⟨areaIndex (0,3,8),true,(68383/500000)⟩⟩,
   .regular ⟨.polynomial 17,[26, 88, 96, 2, 12, 90, 82],⟨areaIndex (3,7,8),true,(969/10000)⟩⟩, .regular ⟨.polynomial 19,[7, 130, 114],⟨areaIndex (0,1,3),true,(64143/200000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 131, 108],⟨areaIndex (0,2,3),true,(152161/500000)⟩⟩, .regular ⟨.polynomial 21,[11, 128, 105],⟨areaIndex (0,2,4),true,(184233/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(184233/500000)⟩, ⟨areaIndex (0,2,3),true,(152161/500000)⟩, ⟨areaIndex (0,1,3),true,(64143/200000)⟩,
   ⟨areaIndex (3,7,8),true,(969/10000)⟩, ⟨areaIndex (0,3,8),true,(68383/500000)⟩, ⟨areaIndex (3,5,7),true,(62681/500000)⟩,
   ⟨areaIndex (1,7,8),true,(32661/250000)⟩, ⟨areaIndex (1,2,8),true,(7621/40000)⟩, ⟨areaIndex (0,2,7),true,(59161/500000)⟩,
   ⟨areaIndex (1,7,9),true,(1656/15625)⟩, ⟨areaIndex (0,1,7),true,(26943/200000)⟩, ⟨areaIndex (4,7,9),true,(66427/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 22,[4, 129, 14],⟨areaIndex (0,3,4),true,(90323/250000)⟩⟩, .regular ⟨.polynomial 23,[8, 115, 107],⟨areaIndex (1,2,4),true,(15061/40000)⟩⟩,
   .regular ⟨.polynomial 25,[116, 8, 96],⟨areaIndex (1,4,7),true,(79161/250000)⟩⟩, .regular ⟨.polynomial 26,[9, 12, 95],⟨areaIndex (1,8,9),true,(82407/250000)⟩⟩,
   .regular ⟨.polynomial 29,[110, 17, 99],⟨areaIndex (2,4,5),true,(323267/1000000)⟩⟩, .regular ⟨.polynomial 55,[19, 103, 100],⟨areaIndex (3,4,5),true,(158763/500000)⟩⟩,
   .regular ⟨.polynomial 30,[5],⟨areaIndex (0,1,3),false,(159677/250000)⟩⟩, .regular ⟨.polynomial 30,[9],⟨areaIndex (0,3,4),false,(135857/200000)⟩⟩,
   .regular ⟨.polynomial 31,[38],⟨areaIndex (0,1,4),false,(305261/1000000)⟩⟩, .regular ⟨.polynomial 56,[3],⟨areaIndex (2,3,5),false,(341237/500000)⟩⟩,
   .regular ⟨.polynomial 34,[33],⟨areaIndex (2,4,5),false,(158091/250000)⟩⟩, .regular ⟨.polynomial 34,[6],⟨areaIndex (2,3,4),false,(676733/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(676733/1000000)⟩, ⟨areaIndex (2,4,5),false,(158091/250000)⟩, ⟨areaIndex (2,3,5),false,(341237/500000)⟩,
   ⟨areaIndex (0,1,4),false,(305261/1000000)⟩, ⟨areaIndex (0,3,4),false,(135857/200000)⟩, ⟨areaIndex (0,1,3),false,(159677/250000)⟩,
   ⟨areaIndex (3,4,5),true,(158763/500000)⟩, ⟨areaIndex (2,4,5),true,(323267/1000000)⟩, ⟨areaIndex (1,8,9),true,(82407/250000)⟩,
   ⟨areaIndex (1,4,7),true,(79161/250000)⟩, ⟨areaIndex (1,2,4),true,(15061/40000)⟩, ⟨areaIndex (0,3,4),true,(90323/250000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[5, 129, 145, 22, 3, 4],⟨areaIndex (0,4,7),false,(525917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[6, 130, 146, 23, 149, 101],⟨areaIndex (1,4,7),false,(309241/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[1, 108, 45, 143, 142, 25],⟨areaIndex (4,8,9),true,(29243/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[106, 0, 41, 144, 153, 13, 135],⟨areaIndex (1,2,8),true,(192417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,9, false⟩,[104, 51, 13, 133, 32, 129],⟨areaIndex (1,7,9),true,(27463/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[54, 20, 23, 134, 137, 126, 38],⟨areaIndex (2,7,9),true,(123047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[4, 112, 24, 132, 48, 53],⟨areaIndex (3,4,8),true,(65889/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[105, 30, 2, 16, 154, 150, 37],⟨areaIndex (0,5,7),true,(72533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[106, 5, 16, 134, 155, 151, 38],⟨areaIndex (0,5,8),true,(27073/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[107, 6, 17, 135, 109, 37],⟨areaIndex (1,3,8),false,(644023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[108, 7, 18, 136, 108],⟨areaIndex (1,8,9),false,(65509/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[0, 115, 6, 29, 53, 4, 123],⟨areaIndex (3,4,7),true,(5779/31250)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(5779/31250)⟩, ⟨areaIndex (1,8,9),false,(65509/100000)⟩, ⟨areaIndex (1,3,8),false,(644023/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(27073/250000)⟩, ⟨areaIndex (0,5,7),true,(72533/500000)⟩, ⟨areaIndex (3,4,8),true,(65889/500000)⟩,
   ⟨areaIndex (2,7,9),true,(123047/1000000)⟩, ⟨areaIndex (1,7,9),true,(27463/250000)⟩, ⟨areaIndex (1,2,8),true,(192417/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(29243/200000)⟩, ⟨areaIndex (1,4,7),false,(309241/500000)⟩, ⟨areaIndex (0,4,7),false,(525917/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[109, 119, 122, 5, 26, 160, 159],⟨areaIndex (0,1,8),true,(65641/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[110, 120, 123, 6, 26, 25, 44],⟨areaIndex (0,2,8),true,(1977/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[111, 121, 124, 7, 159, 53, 6],⟨areaIndex (0,7,8),true,(69541/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[112, 122, 125, 8, 15, 17],⟨areaIndex (2,3,8),false,(114577/200000)⟩⟩,
   .regular ⟨.polynomial 35,[31, 122],⟨areaIndex (1,3,4),true,(2787/4000)⟩⟩, .regular ⟨.polynomial 37,[3, 158, 135],⟨areaIndex (0,2,4),true,(3837/10000)⟩⟩,
   .regular ⟨.polynomial 57,[34, 159, 11],⟨areaIndex (0,3,4),true,(45193/125000)⟩⟩, .regular ⟨.polynomial 38,[160, 4, 125],⟨areaIndex (0,4,7),true,(162541/500000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 156, 124],⟨areaIndex (0,8,9),true,(162541/500000)⟩⟩, .regular ⟨.polynomial 40,[17, 147, 139],⟨areaIndex (1,2,4),true,(378417/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[122, 151, 10],⟨areaIndex (1,4,7),false,(616377/1000000)⟩⟩, .regular ⟨.polynomial 42,[145, 142, 11],⟨areaIndex (2,3,4),true,(23183/62500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(23183/62500)⟩, ⟨areaIndex (1,4,7),false,(616377/1000000)⟩, ⟨areaIndex (1,2,4),true,(378417/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(162541/500000)⟩, ⟨areaIndex (0,4,7),true,(162541/500000)⟩, ⟨areaIndex (0,3,4),true,(45193/125000)⟩,
   ⟨areaIndex (0,2,4),true,(3837/10000)⟩, ⟨areaIndex (1,3,4),true,(2787/4000)⟩, ⟨areaIndex (2,3,8),false,(114577/200000)⟩,
   ⟨areaIndex (0,7,8),true,(69541/500000)⟩, ⟨areaIndex (0,2,8),true,(1977/10000)⟩, ⟨areaIndex (0,1,8),true,(65641/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 43,[143, 18, 47],⟨areaIndex (2,4,9),true,(348901/1000000)⟩⟩, .regular ⟨.polynomial 44,[141, 19, 129],⟨areaIndex (2,8,9),true,(309047/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[19, 136, 133],⟨areaIndex (3,4,5),true,(158889/500000)⟩⟩, .regular ⟨.polynomial 45,[177, 170, 174, 9, 30],⟨areaIndex (0,2,5),true,(14523/100000)⟩⟩,
   .regular ⟨.polynomial 58,[42, 171, 175, 9, 31],⟨areaIndex (0,3,5),true,(41571/200000)⟩⟩, .regular ⟨.polynomial 46,[176, 169, 121, 172, 32],⟨areaIndex (0,5,9),true,(120317/500000)⟩⟩,
   .regular ⟨.polynomial 59,[180, 57, 177, 8, 33],⟨areaIndex (1,2,5),true,(157283/1000000)⟩⟩, .regular ⟨.polynomial 60,[45, 58, 178, 14, 130],⟨areaIndex (0,1,4),true,(110089/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 60, 164, 15, 130],⟨areaIndex (1,2,3),true,(11749/100000)⟩⟩, .regular ⟨.polynomial 47,[0, 145, 16, 154, 33],⟨areaIndex (1,3,9),true,(13987/125000)⟩⟩,
   .regular ⟨.polynomial 48,[2, 7, 177, 17, 38],⟨areaIndex (1,4,5),true,(36723/250000)⟩⟩, .regular ⟨.polynomial 49,[18, 141, 161, 23, 12],⟨areaIndex (3,4,8),true,(133029/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(133029/1000000)⟩, ⟨areaIndex (1,4,5),true,(36723/250000)⟩, ⟨areaIndex (1,3,9),true,(13987/125000)⟩,
   ⟨areaIndex (1,2,3),true,(11749/100000)⟩, ⟨areaIndex (0,1,4),true,(110089/1000000)⟩, ⟨areaIndex (1,2,5),true,(157283/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(120317/500000)⟩, ⟨areaIndex (0,3,5),true,(41571/200000)⟩, ⟨areaIndex (0,2,5),true,(14523/100000)⟩,
   ⟨areaIndex (3,4,5),true,(158889/500000)⟩, ⟨areaIndex (2,8,9),true,(309047/1000000)⟩, ⟨areaIndex (2,4,9),true,(348901/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 61,[14, 172, 11, 58, 168, 16, 134],⟨areaIndex (0,2,7),true,(25143/200000)⟩⟩, .regular ⟨.polynomial 51,[15, 16, 12, 24, 169, 178, 135],⟨areaIndex (0,2,8),true,(49611/250000)⟩⟩,
   .regular ⟨.polynomial 10,[144, 4, 142, 21, 35, 167, 28],⟨areaIndex (4,7,9),true,(68943/500000)⟩⟩, .regular ⟨.polynomial 52,[53, 158, 168, 21, 184, 17, 39],⟨areaIndex (0,1,7),true,(18601/125000)⟩⟩,
   .regular ⟨.polynomial 62,[11, 158, 150, 22, 31, 16, 41],⟨areaIndex (0,3,8),true,(150519/1000000)⟩⟩, .regular ⟨.polynomial 53,[170, 16, 150, 19, 7, 160, 41],⟨areaIndex (1,7,9),true,(1802/15625)⟩⟩,
   .regular ⟨.polynomial 13,[20, 152, 160, 172, 168, 165, 139],⟨areaIndex (1,2,8),true,(48183/250000)⟩⟩, .regular ⟨.polynomial 14,[52, 153, 149, 173, 169, 60, 140],⟨areaIndex (1,7,8),true,(6831/50000)⟩⟩,
   .regular ⟨.polynomial 54,[9, 189, 187, 173, 191, 32, 47],⟨areaIndex (3,5,7),true,(8089/62500)⟩⟩, .regular ⟨.polynomial 63,[23, 154, 20, 174, 177, 33, 143],⟨areaIndex (2,3,7),true,(18973/200000)⟩⟩,
   .regular ⟨.polynomial 64,[60, 153, 29, 37, 14, 156, 50],⟨areaIndex (1,5,8),true,(170057/1000000)⟩⟩, .regular ⟨.polynomial 65,[60, 154, 23, 38, 29, 157, 51],⟨areaIndex (2,5,8),true,(153329/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(153329/1000000)⟩, ⟨areaIndex (1,5,8),true,(170057/1000000)⟩, ⟨areaIndex (2,3,7),true,(18973/200000)⟩,
   ⟨areaIndex (3,5,7),true,(8089/62500)⟩, ⟨areaIndex (1,7,8),true,(6831/50000)⟩, ⟨areaIndex (1,2,8),true,(48183/250000)⟩,
   ⟨areaIndex (1,7,9),true,(1802/15625)⟩, ⟨areaIndex (0,3,8),true,(150519/1000000)⟩, ⟨areaIndex (0,1,7),true,(18601/125000)⟩,
   ⟨areaIndex (4,7,9),true,(68943/500000)⟩, ⟨areaIndex (0,2,8),true,(49611/250000)⟩, ⟨areaIndex (0,2,7),true,(25143/200000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 17,[31, 152, 160, 4, 14, 154, 146],⟨areaIndex (3,7,8),true,(98299/1000000)⟩⟩, .regular ⟨.polynomial 19,[9, 194, 178],⟨areaIndex (0,1,3),true,(41851/125000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 195, 4],⟨areaIndex (0,2,3),true,(15679/50000)⟩⟩, .regular ⟨.polynomial 21,[13, 192, 169],⟨areaIndex (0,2,4),true,(96111/250000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 193, 16],⟨areaIndex (0,3,4),true,(94137/250000)⟩⟩, .regular ⟨.polynomial 23,[10, 179, 171],⟨areaIndex (1,2,4),true,(94683/250000)⟩⟩,
   .regular ⟨.polynomial 25,[180, 10, 160],⟨areaIndex (1,4,7),true,(16131/50000)⟩⟩, .regular ⟨.polynomial 26,[11, 13, 159],⟨areaIndex (1,8,9),true,(86237/250000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 175, 44],⟨areaIndex (2,3,4),true,(372793/1000000)⟩⟩, .regular ⟨.polynomial 29,[175, 9, 164],⟨areaIndex (2,4,5),true,(339329/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[22, 168, 165],⟨areaIndex (3,4,5),true,(319029/1000000)⟩⟩, .regular ⟨.polynomial 30,[6],⟨areaIndex (0,1,3),false,(155863/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(155863/250000)⟩, ⟨areaIndex (3,4,5),true,(319029/1000000)⟩, ⟨areaIndex (2,4,5),true,(339329/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(372793/1000000)⟩, ⟨areaIndex (1,8,9),true,(86237/250000)⟩, ⟨areaIndex (1,4,7),true,(16131/50000)⟩,
   ⟨areaIndex (1,2,4),true,(94683/250000)⟩, ⟨areaIndex (0,3,4),true,(94137/250000)⟩, ⟨areaIndex (0,2,4),true,(96111/250000)⟩,
   ⟨areaIndex (0,2,3),true,(15679/50000)⟩, ⟨areaIndex (0,1,3),true,(41851/125000)⟩, ⟨areaIndex (3,7,8),true,(98299/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 30,[10],⟨areaIndex (0,3,4),false,(83149/125000)⟩⟩, .regular ⟨.polynomial 31,[44],⟨areaIndex (0,1,4),false,(1213/4000)⟩⟩,
   .regular ⟨.polynomial 31,[30],⟨areaIndex (1,3,4),false,(889911/1000000)⟩⟩, .regular ⟨.polynomial 56,[4],⟨areaIndex (2,3,5),false,(680971/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[7],⟨areaIndex (2,4,5),false,(627207/1000000)⟩⟩, .regular ⟨.polynomial 34,[7],⟨areaIndex (2,3,4),false,(660671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[6, 195, 211, 26, 4, 5],⟨areaIndex (0,4,7),false,(20479/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[7, 196, 212, 27, 35, 4],⟨areaIndex (1,4,7),false,(303997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[1, 174, 53, 209, 208, 29],⟨areaIndex (4,8,9),true,(151111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[172, 0, 48, 210, 219, 15, 201],⟨areaIndex (1,2,8),true,(24817/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[60, 21, 26, 199, 202, 191, 44],⟨areaIndex (2,7,9),true,(62099/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[3, 177, 27, 197, 54, 59],⟨areaIndex (3,4,8),true,(134863/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(134863/1000000)⟩, ⟨areaIndex (2,7,9),true,(62099/500000)⟩, ⟨areaIndex (1,2,8),true,(24817/125000)⟩,
   ⟨areaIndex (4,8,9),true,(151111/1000000)⟩, ⟨areaIndex (1,4,7),false,(303997/500000)⟩, ⟨areaIndex (0,4,7),false,(20479/40000)⟩,
   ⟨areaIndex (2,3,4),false,(660671/1000000)⟩, ⟨areaIndex (2,4,5),false,(627207/1000000)⟩, ⟨areaIndex (2,3,5),false,(680971/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(889911/1000000)⟩, ⟨areaIndex (0,1,4),false,(1213/4000)⟩, ⟨areaIndex (0,3,4),false,(83149/125000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[170, 33, 30, 17, 219, 215, 42],⟨areaIndex (0,5,7),true,(73129/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[171, 4, 17, 199, 220, 216, 43],⟨areaIndex (0,5,8),true,(1693/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[172, 5, 18, 200, 166, 177],⟨areaIndex (0,8,9),false,(623697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[173, 6, 19, 201, 12, 41],⟨areaIndex (1,3,8),false,(158841/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[174, 7, 20, 202, 174],⟨areaIndex (1,8,9),false,(325097/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[0, 181, 35, 33, 60, 5, 189],⟨areaIndex (3,4,7),true,(93391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[62, 29, 194, 32, 47, 208, 31],⟨areaIndex (1,5,7),true,(201391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[176, 186, 189, 7, 28, 27, 51],⟨areaIndex (0,2,8),true,(210129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[177, 187, 190, 8, 225, 60, 7],⟨areaIndex (0,7,8),true,(71127/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[178, 188, 191, 9, 15, 17],⟨areaIndex (2,3,8),false,(569303/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[33, 188],⟨areaIndex (1,3,4),true,(698149/1000000)⟩⟩, .regular ⟨.polynomial 37,[3, 224, 201],⟨areaIndex (0,2,4),true,(396129/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(396129/1000000)⟩, ⟨areaIndex (1,3,4),true,(698149/1000000)⟩, ⟨areaIndex (2,3,8),false,(569303/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(71127/500000)⟩, ⟨areaIndex (0,2,8),true,(210129/1000000)⟩, ⟨areaIndex (1,5,7),true,(201391/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(93391/500000)⟩, ⟨areaIndex (1,8,9),false,(325097/500000)⟩, ⟨areaIndex (1,3,8),false,(158841/250000)⟩,
   ⟨areaIndex (0,8,9),false,(623697/1000000)⟩, ⟨areaIndex (0,5,8),true,(1693/15625)⟩, ⟨areaIndex (0,5,7),true,(73129/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 57,[43, 225, 12],⟨areaIndex (0,3,4),true,(189191/500000)⟩⟩, .regular ⟨.polynomial 38,[226, 4, 191],⟨areaIndex (0,4,7),true,(164127/500000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 222, 190],⟨areaIndex (0,8,9),true,(164127/500000)⟩⟩, .regular ⟨.polynomial 39,[12, 6, 191],⟨areaIndex (0,7,9),false,(388443/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[18, 214, 206],⟨areaIndex (1,2,4),true,(48067/125000)⟩⟩, .regular ⟨.polynomial 66,[218, 10, 44],⟨areaIndex (1,3,5),true,(84763/200000)⟩⟩,
   .regular ⟨.polynomial 42,[44, 209, 12],⟨areaIndex (2,3,4),true,(374647/1000000)⟩⟩, .regular ⟨.polynomial 43,[210, 20, 52],⟨areaIndex (2,4,9),true,(88771/250000)⟩⟩,
   .regular ⟨.polynomial 44,[208, 21, 196],⟨areaIndex (2,8,9),true,(155099/500000)⟩⟩, .regular ⟨.polynomial 2,[21, 203, 200],⟨areaIndex (3,4,5),true,(320863/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[244, 237, 241, 10, 32],⟨areaIndex (0,2,5),true,(37501/250000)⟩⟩, .regular ⟨.polynomial 58,[45, 238, 242, 10, 33],⟨areaIndex (0,3,5),true,(218719/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(218719/1000000)⟩, ⟨areaIndex (0,2,5),true,(37501/250000)⟩, ⟨areaIndex (3,4,5),true,(320863/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(155099/500000)⟩, ⟨areaIndex (2,4,9),true,(88771/250000)⟩, ⟨areaIndex (2,3,4),true,(374647/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(84763/200000)⟩, ⟨areaIndex (1,2,4),true,(48067/125000)⟩, ⟨areaIndex (0,7,9),false,(388443/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(164127/500000)⟩, ⟨areaIndex (0,4,7),true,(164127/500000)⟩, ⟨areaIndex (0,3,4),true,(189191/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 46,[243, 236, 188, 239, 34],⟨areaIndex (0,5,9),true,(24223/100000)⟩⟩, .regular ⟨.polynomial 59,[247, 62, 244, 8, 35],⟨areaIndex (1,2,5),true,(162977/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[48, 63, 245, 15, 197],⟨areaIndex (0,1,4),true,(115241/1000000)⟩⟩, .regular ⟨.polynomial 4,[10, 65, 231, 16, 197],⟨areaIndex (1,2,3),true,(60357/500000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 212, 17, 221, 34],⟨areaIndex (1,3,9),true,(28817/250000)⟩⟩, .regular ⟨.polynomial 48,[2, 7, 244, 18, 40],⟨areaIndex (1,4,5),true,(30639/200000)⟩⟩,
   .regular ⟨.polynomial 49,[19, 208, 228, 24, 34],⟨areaIndex (3,4,8),true,(423/3125)⟩⟩, .regular ⟨.polynomial 61,[14, 239, 11, 63, 235, 17, 201],⟨areaIndex (0,2,7),true,(16651/125000)⟩⟩,
   .regular ⟨.polynomial 10,[210, 3, 208, 21, 35, 233, 28],⟨areaIndex (4,7,9),true,(7059/50000)⟩⟩, .regular ⟨.polynomial 52,[55, 224, 234, 21, 250, 16, 39],⟨areaIndex (0,1,7),true,(7851/50000)⟩⟩,
   .regular ⟨.polynomial 62,[10, 224, 216, 22, 32, 15, 41],⟨areaIndex (0,3,8),true,(9743/62500)⟩⟩, .regular ⟨.polynomial 53,[236, 15, 216, 18, 6, 226, 41],⟨areaIndex (1,7,9),true,(120339/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(120339/1000000)⟩, ⟨areaIndex (0,3,8),true,(9743/62500)⟩, ⟨areaIndex (0,1,7),true,(7851/50000)⟩,
   ⟨areaIndex (4,7,9),true,(7059/50000)⟩, ⟨areaIndex (0,2,7),true,(16651/125000)⟩, ⟨areaIndex (3,4,8),true,(423/3125)⟩,
   ⟨areaIndex (1,4,5),true,(30639/200000)⟩, ⟨areaIndex (1,3,9),true,(28817/250000)⟩, ⟨areaIndex (1,2,3),true,(60357/500000)⟩,
   ⟨areaIndex (0,1,4),true,(115241/1000000)⟩, ⟨areaIndex (1,2,5),true,(162977/1000000)⟩, ⟨areaIndex (0,5,9),true,(24223/100000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 14,[53, 218, 214, 18, 234, 63, 205],⟨areaIndex (1,7,8),true,(139469/1000000)⟩⟩, .regular ⟨.polynomial 54,[7, 254, 252, 238, 256, 31, 47],⟨areaIndex (3,5,7),true,(8299/62500)⟩⟩,
   .regular ⟨.polynomial 63,[21, 219, 18, 239, 242, 32, 208],⟨areaIndex (2,3,7),true,(96337/1000000)⟩⟩, .regular ⟨.polynomial 64,[61, 218, 28, 37, 12, 221, 50],⟨areaIndex (1,5,8),true,(176641/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[61, 219, 21, 38, 28, 222, 51],⟨areaIndex (2,5,8),true,(160249/1000000)⟩⟩, .regular ⟨.polynomial 17,[30, 217, 225, 4, 12, 219, 211],⟨areaIndex (3,7,8),true,(99091/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 259, 243],⟨areaIndex (0,1,3),true,(17151/50000)⟩⟩, .regular ⟨.polynomial 20,[11, 260, 4],⟨areaIndex (0,2,3),true,(64509/200000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 257, 13],⟨areaIndex (0,3,4),true,(48031/125000)⟩⟩, .regular ⟨.polynomial 67,[246, 38, 7],⟨areaIndex (1,3,5),true,(17087/40000)⟩⟩,
   .regular ⟨.polynomial 25,[244, 9, 224],⟨areaIndex (1,4,7),true,(325469/1000000)⟩⟩, .regular ⟨.polynomial 26,[10, 11, 223],⟨areaIndex (1,8,9),true,(44101/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(44101/125000)⟩, ⟨areaIndex (1,4,7),true,(325469/1000000)⟩, ⟨areaIndex (1,3,5),true,(17087/40000)⟩,
   ⟨areaIndex (0,3,4),true,(48031/125000)⟩, ⟨areaIndex (0,2,3),true,(64509/200000)⟩, ⟨areaIndex (0,1,3),true,(17151/50000)⟩,
   ⟨areaIndex (3,7,8),true,(99091/1000000)⟩, ⟨areaIndex (2,5,8),true,(160249/1000000)⟩, ⟨areaIndex (1,5,8),true,(176641/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(96337/1000000)⟩, ⟨areaIndex (3,5,7),true,(8299/62500)⟩, ⟨areaIndex (1,7,8),true,(139469/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 27,[9, 239, 42],⟨areaIndex (2,3,4),true,(376119/1000000)⟩⟩, .regular ⟨.polynomial 29,[239, 8, 228],⟨areaIndex (2,4,5),true,(346249/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[19, 232, 229],⟨areaIndex (3,4,5),true,(4017/12500)⟩⟩, .regular ⟨.polynomial 30,[6],⟨areaIndex (0,1,3),false,(76969/125000)⟩⟩,
   .regular ⟨.polynomial 30,[9],⟨areaIndex (0,3,4),false,(32849/50000)⟩⟩, .regular ⟨.polynomial 31,[42],⟨areaIndex (0,1,4),false,(301851/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[27],⟨areaIndex (1,3,4),false,(884759/1000000)⟩⟩, .support 68 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [21, 39] ⟨areaIndex (0,1,9),true,(97397/1000000)⟩,
   .regular ⟨.polynomial 56,[5],⟨areaIndex (2,3,5),false,(8483/12500)⟩⟩, .regular ⟨.polynomial 34,[8],⟨areaIndex (2,4,5),false,(623881/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[8],⟨areaIndex (2,3,4),false,(653751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[7, 260, 276, 25, 5, 6],⟨areaIndex (0,4,7),false,(504117/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(504117/1000000)⟩, ⟨areaIndex (2,3,4),false,(653751/1000000)⟩, ⟨areaIndex (2,4,5),false,(623881/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(8483/12500)⟩, ⟨areaIndex (0,1,9),true,(97397/1000000)⟩, ⟨areaIndex (1,3,4),false,(884759/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(301851/1000000)⟩, ⟨areaIndex (0,3,4),false,(32849/50000)⟩, ⟨areaIndex (0,1,3),false,(76969/125000)⟩,
   ⟨areaIndex (3,4,5),true,(4017/12500)⟩, ⟨areaIndex (2,4,5),true,(346249/1000000)⟩, ⟨areaIndex (2,3,4),true,(376119/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[8, 261, 277, 26, 33, 5],⟨areaIndex (1,4,7),false,(120019/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[1, 239, 52, 274, 273, 28],⟨areaIndex (4,8,9),true,(77037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[237, 0, 47, 275, 284, 45, 266],⟨areaIndex (1,2,8),true,(20173/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[59, 21, 26, 264, 267, 256, 42],⟨areaIndex (2,7,9),true,(124791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[3, 242, 27, 262, 53, 58],⟨areaIndex (3,4,8),true,(68571/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[235, 32, 29, 18, 284, 280, 40],⟨areaIndex (0,5,7),true,(14731/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[236, 4, 18, 264, 285, 281, 41],⟨areaIndex (0,5,8),true,(54259/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[237, 5, 19, 265, 11, 242],⟨areaIndex (0,8,9),false,(310099/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[238, 6, 20, 266, 13, 39],⟨areaIndex (1,3,8),false,(39271/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[239, 7, 21, 267, 239],⟨areaIndex (1,8,9),false,(647231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,9, true⟩,[0, 246, 34, 33, 14, 2],⟨areaIndex (0,7,9),false,(95861/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[1, 247, 35, 34, 60, 6, 255],⟨areaIndex (3,4,7),true,(588/3125)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(588/3125)⟩, ⟨areaIndex (0,7,9),false,(95861/250000)⟩, ⟨areaIndex (1,8,9),false,(647231/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(39271/62500)⟩, ⟨areaIndex (0,8,9),false,(310099/500000)⟩, ⟨areaIndex (0,5,8),true,(54259/500000)⟩,
   ⟨areaIndex (0,5,7),true,(14731/100000)⟩, ⟨areaIndex (3,4,8),true,(68571/500000)⟩, ⟨areaIndex (2,7,9),true,(124791/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(20173/100000)⟩, ⟨areaIndex (4,8,9),true,(77037/500000)⟩, ⟨areaIndex (1,4,7),false,(120019/200000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[62, 30, 260, 33, 46, 26, 32],⟨areaIndex (1,5,7),true,(208447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[242, 252, 255, 8, 29, 61, 50],⟨areaIndex (0,2,8),true,(216671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[243, 253, 256, 9, 291, 60, 8],⟨areaIndex (0,7,8),true,(71607/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[244, 254, 257, 10, 16, 18],⟨areaIndex (2,3,8),false,(566613/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[34, 254],⟨areaIndex (1,3,4),true,(698941/1000000)⟩⟩, .regular ⟨.polynomial 37,[3, 290, 267],⟨areaIndex (0,2,4),true,(402671/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[43, 291, 13],⟨areaIndex (0,3,4),true,(38603/100000)⟩⟩, .regular ⟨.polynomial 38,[292, 4, 257],⟨areaIndex (0,4,7),true,(164607/500000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 288, 256],⟨areaIndex (0,8,9),true,(164607/500000)⟩⟩, .regular ⟨.polynomial 40,[18, 279, 271],⟨areaIndex (1,2,4),true,(38773/100000)⟩⟩,
   .regular ⟨.polynomial 66,[283, 9, 44],⟨areaIndex (1,3,5),true,(434231/1000000)⟩⟩, .regular ⟨.polynomial 42,[44, 274, 11],⟨areaIndex (2,3,4),true,(377497/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(377497/1000000)⟩, ⟨areaIndex (1,3,5),true,(434231/1000000)⟩, ⟨areaIndex (1,2,4),true,(38773/100000)⟩,
   ⟨areaIndex (0,8,9),true,(164607/500000)⟩, ⟨areaIndex (0,4,7),true,(164607/500000)⟩, ⟨areaIndex (0,3,4),true,(38603/100000)⟩,
   ⟨areaIndex (0,2,4),true,(402671/1000000)⟩, ⟨areaIndex (1,3,4),true,(698941/1000000)⟩, ⟨areaIndex (2,3,8),false,(566613/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(71607/500000)⟩, ⟨areaIndex (0,2,8),true,(216671/1000000)⟩, ⟨areaIndex (1,5,7),true,(208447/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 43,[275, 20, 51],⟨areaIndex (2,4,9),true,(358971/1000000)⟩⟩, .regular ⟨.polynomial 44,[273, 21, 261],⟨areaIndex (2,8,9),true,(310791/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[21, 268, 265],⟨areaIndex (3,4,5),true,(161571/500000)⟩⟩, .regular ⟨.polynomial 45,[309, 302, 306, 9, 33],⟨areaIndex (0,2,5),true,(30543/200000)⟩⟩,
   .regular ⟨.polynomial 58,[45, 303, 307, 9, 34],⟨areaIndex (0,3,5),true,(224619/1000000)⟩⟩, .regular ⟨.polynomial 69,[308, 9, 55, 304, 35],⟨areaIndex (0,5,7),true,(9363/62500)⟩⟩,
   .regular ⟨.polynomial 46,[309, 302, 34, 305, 36],⟨areaIndex (0,5,9),true,(60957/250000)⟩⟩, .regular ⟨.polynomial 59,[313, 61, 310, 9, 37],⟨areaIndex (1,2,5),true,(83329/500000)⟩⟩,
   .regular ⟨.polynomial 60,[49, 62, 311, 15, 263],⟨areaIndex (0,1,4),true,(118717/1000000)⟩⟩, .regular ⟨.polynomial 4,[11, 64, 297, 16, 263],⟨areaIndex (1,2,3),true,(61329/500000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 278, 17, 287, 35],⟨areaIndex (1,3,9),true,(116877/1000000)⟩⟩, .regular ⟨.polynomial 48,[2, 8, 310, 18, 42],⟨areaIndex (1,4,5),true,(157331/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(157331/1000000)⟩, ⟨areaIndex (1,3,9),true,(116877/1000000)⟩, ⟨areaIndex (1,2,3),true,(61329/500000)⟩,
   ⟨areaIndex (0,1,4),true,(118717/1000000)⟩, ⟨areaIndex (1,2,5),true,(83329/500000)⟩, ⟨areaIndex (0,5,9),true,(60957/250000)⟩,
   ⟨areaIndex (0,5,7),true,(9363/62500)⟩, ⟨areaIndex (0,3,5),true,(224619/1000000)⟩, ⟨areaIndex (0,2,5),true,(30543/200000)⟩,
   ⟨areaIndex (3,4,5),true,(161571/500000)⟩, ⟨areaIndex (2,8,9),true,(310791/1000000)⟩, ⟨areaIndex (2,4,9),true,(358971/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 49,[19, 274, 294, 24, 35],⟨areaIndex (3,4,8),true,(68739/500000)⟩⟩, .regular ⟨.polynomial 61,[15, 305, 12, 63, 301, 17, 267],⟨areaIndex (0,2,7),true,(137583/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[276, 3, 274, 21, 36, 299, 29],⟨areaIndex (4,7,9),true,(143553/1000000)⟩⟩, .regular ⟨.polynomial 52,[56, 290, 300, 21, 316, 17, 40],⟨areaIndex (0,1,7),true,(32247/200000)⟩⟩,
   .regular ⟨.polynomial 62,[11, 290, 282, 22, 33, 16, 42],⟨areaIndex (0,3,8),true,(15917/100000)⟩⟩, .regular ⟨.polynomial 53,[302, 16, 282, 19, 6, 292, 42],⟨areaIndex (1,7,9),true,(122849/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[55, 284, 280, 19, 300, 64, 271],⟨areaIndex (1,7,8),true,(35529/250000)⟩⟩, .regular ⟨.polynomial 54,[7, 320, 318, 304, 322, 31, 49],⟨areaIndex (3,5,7),true,(67549/500000)⟩⟩,
   .regular ⟨.polynomial 63,[22, 285, 19, 305, 308, 32, 274],⟨areaIndex (2,3,7),true,(97217/1000000)⟩⟩, .regular ⟨.polynomial 64,[62, 284, 28, 38, 12, 287, 52],⟨areaIndex (1,5,8),true,(180811/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[62, 285, 22, 39, 28, 288, 53],⟨areaIndex (2,5,8),true,(165013/1000000)⟩⟩, .regular ⟨.polynomial 17,[30, 283, 291, 4, 12, 285, 277],⟨areaIndex (3,7,8),true,(3113/31250)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(3113/31250)⟩, ⟨areaIndex (2,5,8),true,(165013/1000000)⟩, ⟨areaIndex (1,5,8),true,(180811/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(97217/1000000)⟩, ⟨areaIndex (3,5,7),true,(67549/500000)⟩, ⟨areaIndex (1,7,8),true,(35529/250000)⟩,
   ⟨areaIndex (1,7,9),true,(122849/1000000)⟩, ⟨areaIndex (0,3,8),true,(15917/100000)⟩, ⟨areaIndex (0,1,7),true,(32247/200000)⟩,
   ⟨areaIndex (4,7,9),true,(143553/1000000)⟩, ⟨areaIndex (0,2,7),true,(137583/1000000)⟩, ⟨areaIndex (3,4,8),true,(68739/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 19,[8, 325, 309],⟨areaIndex (0,1,3),true,(69447/200000)⟩⟩, .regular ⟨.polynomial 20,[11, 326, 4],⟨areaIndex (0,2,3),true,(1639/5000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 323, 13],⟨areaIndex (0,3,4),true,(24353/62500)⟩⟩, .regular ⟨.polynomial 67,[312, 38, 7],⟨areaIndex (1,3,5),true,(87309/200000)⟩⟩,
   .regular ⟨.polynomial 25,[310, 9, 290],⟨areaIndex (1,4,7),true,(82029/250000)⟩⟩, .regular ⟨.polynomial 26,[10, 11, 289],⟨areaIndex (1,8,9),true,(71593/200000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 305, 42],⟨areaIndex (2,3,4),true,(378377/1000000)⟩⟩, .regular ⟨.polynomial 29,[305, 8, 294],⟨areaIndex (2,4,5),true,(351013/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[19, 298, 295],⟨areaIndex (3,4,5),true,(161739/500000)⟩⟩, .regular ⟨.polynomial 30,[6],⟨areaIndex (0,1,3),false,(38147/62500)⟩⟩,
   .regular ⟨.polynomial 30,[9],⟨areaIndex (0,3,4),false,(130553/200000)⟩⟩, .regular ⟨.polynomial 31,[42],⟨areaIndex (0,1,4),false,(301059/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(301059/1000000)⟩, ⟨areaIndex (0,3,4),false,(130553/200000)⟩, ⟨areaIndex (0,1,3),false,(38147/62500)⟩,
   ⟨areaIndex (3,4,5),true,(161739/500000)⟩, ⟨areaIndex (2,4,5),true,(351013/1000000)⟩, ⟨areaIndex (2,3,4),true,(378377/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(71593/200000)⟩, ⟨areaIndex (1,4,7),true,(82029/250000)⟩, ⟨areaIndex (1,3,5),true,(87309/200000)⟩,
   ⟨areaIndex (0,3,4),true,(24353/62500)⟩, ⟨areaIndex (0,2,3),true,(1639/5000)⟩, ⟨areaIndex (0,1,3),true,(69447/200000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 31,[27],⟨areaIndex (1,3,4),false,(881283/1000000)⟩⟩, .support 68 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [21, 50] ⟨areaIndex (0,1,9),true,(63/625)⟩,
   .regular ⟨.polynomial 56,[5],⟨areaIndex (2,3,5),false,(338261/500000)⟩⟩, .regular ⟨.polynomial 34,[8],⟨areaIndex (2,4,5),false,(621623/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[8],⟨areaIndex (2,3,4),false,(648987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[7, 326, 342, 25, 5, 6],⟨areaIndex (0,4,7),false,(499713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[8, 327, 343, 26, 33, 5],⟨areaIndex (1,4,7),false,(59463/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[1, 305, 52, 340, 339, 28],⟨areaIndex (4,8,9),true,(77937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[303, 0, 47, 341, 350, 46, 332],⟨areaIndex (1,2,8),true,(203243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[60, 21, 26, 330, 333, 322, 43],⟨areaIndex (2,7,9),true,(25047/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[3, 308, 27, 328, 53, 58],⟨areaIndex (3,4,8),true,(69371/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[301, 3, 17, 329, 350, 346, 40],⟨areaIndex (0,5,8),true,(27171/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(27171/250000)⟩, ⟨areaIndex (3,4,8),true,(69371/500000)⟩, ⟨areaIndex (2,7,9),true,(25047/200000)⟩,
   ⟨areaIndex (1,2,8),true,(203243/1000000)⟩, ⟨areaIndex (4,8,9),true,(77937/500000)⟩, ⟨areaIndex (1,4,7),false,(59463/100000)⟩,
   ⟨areaIndex (0,4,7),false,(499713/1000000)⟩, ⟨areaIndex (2,3,4),false,(648987/1000000)⟩, ⟨areaIndex (2,4,5),false,(621623/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(338261/500000)⟩, ⟨areaIndex (0,1,9),true,(63/625)⟩, ⟨areaIndex (1,3,4),false,(881283/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[302, 4, 18, 330, 10, 307],⟨areaIndex (0,8,9),false,(617637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[303, 5, 19, 331, 12, 38],⟨areaIndex (1,3,8),false,(623879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[304, 6, 20, 332, 304],⟨areaIndex (1,8,9),false,(645431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,9, true⟩,[0, 311, 33, 32, 13, 2],⟨areaIndex (0,7,9),false,(189061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[1, 312, 34, 33, 59, 5, 320],⟨areaIndex (3,4,7),true,(23627/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[61, 29, 325, 32, 45, 25, 31],⟨areaIndex (1,5,7),true,(213383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[307, 317, 320, 7, 28, 60, 50],⟨areaIndex (0,2,8),true,(220397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[308, 318, 321, 8, 356, 59, 49],⟨areaIndex (0,7,8),true,(144109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[309, 319, 322, 9, 15, 17],⟨areaIndex (2,3,8),false,(564411/1000000)⟩⟩, .regular ⟨.polynomial 35,[33, 319],⟨areaIndex (1,3,4),true,(349733/500000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 355, 332],⟨areaIndex (0,2,4),true,(406397/1000000)⟩⟩, .regular ⟨.polynomial 57,[42, 356, 12],⟨areaIndex (0,3,4),true,(6108/15625)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(6108/15625)⟩, ⟨areaIndex (0,2,4),true,(406397/1000000)⟩, ⟨areaIndex (1,3,4),true,(349733/500000)⟩,
   ⟨areaIndex (2,3,8),false,(564411/1000000)⟩, ⟨areaIndex (0,7,8),true,(144109/1000000)⟩, ⟨areaIndex (0,2,8),true,(220397/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(213383/1000000)⟩, ⟨areaIndex (3,4,7),true,(23627/125000)⟩, ⟨areaIndex (0,7,9),false,(189061/500000)⟩,
   ⟨areaIndex (1,8,9),false,(645431/1000000)⟩, ⟨areaIndex (1,3,8),false,(623879/1000000)⟩, ⟨areaIndex (0,8,9),false,(617637/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 38,[357, 4, 322],⟨areaIndex (0,4,7),true,(330109/1000000)⟩⟩, .regular ⟨.polynomial 39,[5, 353, 321],⟨areaIndex (0,8,9),true,(330109/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[17, 344, 336],⟨areaIndex (1,2,4),true,(389243/1000000)⟩⟩, .regular ⟨.polynomial 66,[348, 9, 43],⟨areaIndex (1,3,5),true,(441481/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[43, 339, 11],⟨areaIndex (2,3,4),true,(379233/1000000)⟩⟩, .regular ⟨.polynomial 43,[340, 19, 50],⟨areaIndex (2,4,9),true,(90447/250000)⟩⟩,
   .regular ⟨.polynomial 44,[338, 20, 326],⟨areaIndex (2,8,9),true,(62247/200000)⟩⟩, .regular ⟨.polynomial 2,[20, 333, 330],⟨areaIndex (3,4,5),true,(162371/500000)⟩⟩,
   .regular ⟨.polynomial 45,[374, 367, 371, 9, 32],⟨areaIndex (0,2,5),true,(38567/250000)⟩⟩, .regular ⟨.polynomial 58,[44, 368, 372, 9, 33],⟨areaIndex (0,3,5),true,(11401/50000)⟩⟩,
   .regular ⟨.polynomial 69,[373, 9, 54, 369, 34],⟨areaIndex (0,5,7),true,(7589/50000)⟩⟩, .regular ⟨.polynomial 46,[374, 367, 33, 370, 35],⟨areaIndex (0,5,9),true,(245521/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(245521/1000000)⟩, ⟨areaIndex (0,5,7),true,(7589/50000)⟩, ⟨areaIndex (0,3,5),true,(11401/50000)⟩,
   ⟨areaIndex (0,2,5),true,(38567/250000)⟩, ⟨areaIndex (3,4,5),true,(162371/500000)⟩, ⟨areaIndex (2,8,9),true,(62247/200000)⟩,
   ⟨areaIndex (2,4,9),true,(90447/250000)⟩, ⟨areaIndex (2,3,4),true,(379233/1000000)⟩, ⟨areaIndex (1,3,5),true,(441481/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(389243/1000000)⟩, ⟨areaIndex (0,8,9),true,(330109/1000000)⟩, ⟨areaIndex (0,4,7),true,(330109/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 59,[378, 60, 375, 9, 36],⟨areaIndex (1,2,5),true,(168841/1000000)⟩⟩, .regular ⟨.polynomial 60,[48, 61, 376, 15, 328],⟨areaIndex (0,1,4),true,(120869/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 63, 362, 16, 328],⟨areaIndex (1,2,3),true,(15451/125000)⟩⟩, .regular ⟨.polynomial 47,[0, 343, 17, 352, 34],⟨areaIndex (1,3,9),true,(58973/500000)⟩⟩,
   .regular ⟨.polynomial 48,[2, 8, 375, 18, 41],⟨areaIndex (1,4,5),true,(19973/125000)⟩⟩, .regular ⟨.polynomial 70,[3, 33, 373, 359, 331],⟨areaIndex (0,4,8),true,(93237/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[0, 63, 374, 340, 36],⟨areaIndex (4,8,9),true,(77971/500000)⟩⟩, .regular ⟨.polynomial 49,[21, 341, 361, 26, 36],⟨areaIndex (3,4,8),true,(69479/500000)⟩⟩,
   .regular ⟨.polynomial 61,[17, 372, 14, 64, 368, 19, 334],⟨areaIndex (0,2,7),true,(140033/1000000)⟩⟩, .regular ⟨.polynomial 10,[343, 5, 341, 23, 2, 366, 31],⟨areaIndex (4,7,9),true,(29019/200000)⟩⟩,
   .regular ⟨.polynomial 52,[57, 357, 367, 23, 383, 19, 41],⟨areaIndex (0,1,7),true,(81887/500000)⟩⟩, .regular ⟨.polynomial 62,[13, 357, 349, 24, 35, 18, 43],⟨areaIndex (0,3,8),true,(80609/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(80609/500000)⟩, ⟨areaIndex (0,1,7),true,(81887/500000)⟩, ⟨areaIndex (4,7,9),true,(29019/200000)⟩,
   ⟨areaIndex (0,2,7),true,(140033/1000000)⟩, ⟨areaIndex (3,4,8),true,(69479/500000)⟩, ⟨areaIndex (4,8,9),true,(77971/500000)⟩,
   ⟨areaIndex (0,4,8),true,(93237/1000000)⟩, ⟨areaIndex (1,4,5),true,(19973/125000)⟩, ⟨areaIndex (1,3,9),true,(58973/500000)⟩,
   ⟨areaIndex (1,2,3),true,(15451/125000)⟩, ⟨areaIndex (0,1,4),true,(120869/1000000)⟩, ⟨areaIndex (1,2,5),true,(168841/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 53,[369, 18, 349, 21, 8, 359, 43],⟨areaIndex (1,7,9),true,(31131/250000)⟩⟩, .regular ⟨.polynomial 14,[56, 351, 347, 21, 367, 65, 338],⟨areaIndex (1,7,8),true,(7203/50000)⟩⟩,
   .regular ⟨.polynomial 54,[9, 387, 385, 371, 389, 33, 50],⟨areaIndex (3,5,7),true,(34119/250000)⟩⟩, .regular ⟨.polynomial 63,[24, 352, 21, 372, 375, 34, 341],⟨areaIndex (2,3,7),true,(24439/250000)⟩⟩,
   .regular ⟨.polynomial 64,[63, 351, 30, 40, 14, 354, 53],⟨areaIndex (1,5,8),true,(3663/20000)⟩⟩, .regular ⟨.polynomial 65,[63, 352, 24, 41, 30, 355, 54],⟨areaIndex (2,5,8),true,(167743/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[32, 350, 358, 4, 14, 352, 344],⟨areaIndex (3,7,8),true,(6249/62500)⟩⟩, .regular ⟨.polynomial 19,[8, 392, 376],⟨areaIndex (0,1,3),true,(174887/500000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 393, 4],⟨areaIndex (0,2,3),true,(330789/1000000)⟩⟩, .regular ⟨.polynomial 21,[38, 15, 367],⟨areaIndex (0,2,4),true,(203317/500000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 16, 14],⟨areaIndex (0,3,4),true,(393413/1000000)⟩⟩, .regular ⟨.polynomial 72,[17, 39, 357],⟨areaIndex (0,4,7),true,(165173/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(165173/500000)⟩, ⟨areaIndex (0,3,4),true,(393413/1000000)⟩, ⟨areaIndex (0,2,4),true,(203317/500000)⟩,
   ⟨areaIndex (0,2,3),true,(330789/1000000)⟩, ⟨areaIndex (0,1,3),true,(174887/500000)⟩, ⟨areaIndex (3,7,8),true,(6249/62500)⟩,
   ⟨areaIndex (2,5,8),true,(167743/1000000)⟩, ⟨areaIndex (1,5,8),true,(3663/20000)⟩, ⟨areaIndex (2,3,7),true,(24439/250000)⟩,
   ⟨areaIndex (3,5,7),true,(34119/250000)⟩, ⟨areaIndex (1,7,8),true,(7203/50000)⟩, ⟨areaIndex (1,7,9),true,(31131/250000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 67,[381, 42, 9],⟨areaIndex (1,3,5),true,(442859/1000000)⟩⟩, .regular ⟨.polynomial 25,[379, 11, 359],⟨areaIndex (1,4,7),true,(16503/50000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 13, 358],⟨areaIndex (1,8,9),true,(22599/62500)⟩⟩, .regular ⟨.polynomial 27,[11, 374, 46],⟨areaIndex (2,3,4),true,(94943/250000)⟩⟩,
   .regular ⟨.polynomial 29,[374, 10, 363],⟨areaIndex (2,4,5),true,(353743/1000000)⟩⟩, .regular ⟨.polynomial 30,[6],⟨areaIndex (0,1,3),false,(606587/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[10],⟨areaIndex (0,3,4),false,(325113/500000)⟩⟩, .regular ⟨.polynomial 31,[45],⟨areaIndex (0,1,4),false,(150267/500000)⟩⟩,
   .regular ⟨.polynomial 31,[30],⟨areaIndex (1,3,4),false,(879131/1000000)⟩⟩, .support 68 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [22, 53] ⟨areaIndex (0,1,9),true,(103239/1000000)⟩,
   .regular ⟨.polynomial 34,[6],⟨areaIndex (2,4,5),false,(155057/250000)⟩⟩, .regular ⟨.polynomial 34,[6],⟨areaIndex (2,3,4),false,(646257/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(646257/1000000)⟩, ⟨areaIndex (2,4,5),false,(155057/250000)⟩, ⟨areaIndex (0,1,9),true,(103239/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(879131/1000000)⟩, ⟨areaIndex (0,1,4),false,(150267/500000)⟩, ⟨areaIndex (0,3,4),false,(325113/500000)⟩,
   ⟨areaIndex (0,1,3),false,(606587/1000000)⟩, ⟨areaIndex (2,4,5),true,(353743/1000000)⟩, ⟨areaIndex (2,3,4),true,(94943/250000)⟩,
   ⟨areaIndex (1,8,9),true,(22599/62500)⟩, ⟨areaIndex (1,4,7),true,(16503/50000)⟩, ⟨areaIndex (1,3,5),true,(442859/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[6, 393, 409, 25, 4, 5],⟨areaIndex (0,4,7),false,(248461/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[7, 394, 410, 26, 35, 4],⟨areaIndex (1,4,7),false,(591029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[1, 372, 54, 32, 406, 28],⟨areaIndex (4,8,9),true,(157107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[370, 0, 49, 33, 417, 48, 399],⟨areaIndex (1,2,8),true,(20411/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[62, 21, 26, 397, 400, 389, 45],⟨areaIndex (2,7,9),true,(125531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[3, 375, 27, 395, 55, 60],⟨areaIndex (3,4,8),true,(27961/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[368, 3, 15, 396, 40, 410],⟨areaIndex (0,4,8),true,(93403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[369, 4, 16, 397, 418, 414, 43],⟨areaIndex (0,5,8),true,(5443/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[370, 5, 17, 398, 10, 375],⟨areaIndex (0,8,9),false,(38491/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[371, 6, 18, 399, 12, 41],⟨areaIndex (1,3,8),false,(621003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[372, 7, 19, 400, 372],⟨areaIndex (1,8,9),false,(322099/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,9, true⟩,[0, 379, 34, 33, 13, 2],⟨areaIndex (0,7,9),false,(187161/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,7,9),false,(187161/500000)⟩, ⟨areaIndex (1,8,9),false,(322099/500000)⟩, ⟨areaIndex (1,3,8),false,(621003/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(38491/62500)⟩, ⟨areaIndex (0,5,8),true,(5443/50000)⟩, ⟨areaIndex (0,4,8),true,(93403/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(27961/200000)⟩, ⟨areaIndex (2,7,9),true,(125531/1000000)⟩, ⟨areaIndex (1,2,8),true,(20411/100000)⟩,
   ⟨areaIndex (4,8,9),true,(157107/1000000)⟩, ⟨areaIndex (1,4,7),false,(591029/1000000)⟩, ⟨areaIndex (0,4,7),false,(248461/500000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[1, 380, 35, 34, 62, 6, 388],⟨areaIndex (3,4,7),true,(237/1250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[64, 30, 393, 33, 48, 24, 32],⟨areaIndex (1,5,7),true,(21647/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[375, 385, 388, 8, 29, 28, 53],⟨areaIndex (0,2,8),true,(111281/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[376, 386, 389, 9, 424, 27, 52],⟨areaIndex (0,7,8),true,(4527/31250)⟩⟩,
   .regular ⟨.polynomial 35,[33, 386],⟨areaIndex (1,3,4),true,(349917/500000)⟩⟩, .regular ⟨.polynomial 37,[2, 10, 399],⟨areaIndex (0,2,4),true,(81793/200000)⟩⟩,
   .regular ⟨.polynomial 57,[42, 11, 12],⟨areaIndex (0,3,4),true,(197213/500000)⟩⟩, .regular ⟨.polynomial 38,[12, 3, 389],⟨areaIndex (0,4,7),true,(331267/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 420, 388],⟨areaIndex (0,8,9),true,(20679/62500)⟩⟩, .regular ⟨.polynomial 40,[17, 411, 403],⟨areaIndex (1,2,4),true,(39011/100000)⟩⟩,
   .regular ⟨.polynomial 66,[415, 8, 43],⟨areaIndex (1,3,5),true,(222973/500000)⟩⟩, .regular ⟨.polynomial 42,[43, 406, 10],⟨areaIndex (2,3,4),true,(95089/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(95089/250000)⟩, ⟨areaIndex (1,3,5),true,(222973/500000)⟩, ⟨areaIndex (1,2,4),true,(39011/100000)⟩,
   ⟨areaIndex (0,8,9),true,(20679/62500)⟩, ⟨areaIndex (0,4,7),true,(331267/1000000)⟩, ⟨areaIndex (0,3,4),true,(197213/500000)⟩,
   ⟨areaIndex (0,2,4),true,(81793/200000)⟩, ⟨areaIndex (1,3,4),true,(349917/500000)⟩, ⟨areaIndex (0,7,8),true,(4527/31250)⟩,
   ⟨areaIndex (0,2,8),true,(111281/500000)⟩, ⟨areaIndex (1,5,7),true,(21647/100000)⟩, ⟨areaIndex (3,4,7),true,(237/1250)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 43,[407, 19, 50],⟨areaIndex (2,4,9),true,(181813/500000)⟩⟩, .regular ⟨.polynomial 44,[405, 20, 393],⟨areaIndex (2,8,9),true,(311531/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[20, 400, 397],⟨areaIndex (3,4,5),true,(65161/200000)⟩⟩, .regular ⟨.polynomial 45,[441, 434, 438, 9, 31],⟨areaIndex (0,2,5),true,(38833/250000)⟩⟩,
   .regular ⟨.polynomial 58,[44, 435, 439, 9, 32],⟨areaIndex (0,3,5),true,(57573/250000)⟩⟩, .regular ⟨.polynomial 69,[440, 9, 54, 436, 33],⟨areaIndex (0,5,7),true,(15319/100000)⟩⟩,
   .regular ⟨.polynomial 46,[441, 434, 32, 437, 34],⟨areaIndex (0,5,9),true,(15419/62500)⟩⟩, .regular ⟨.polynomial 60,[47, 62, 442, 14, 394],⟨areaIndex (0,1,4),true,(122173/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 64, 428, 15, 394],⟨areaIndex (1,2,3),true,(62113/500000)⟩⟩, .regular ⟨.polynomial 47,[0, 409, 16, 418, 33],⟨areaIndex (1,3,9),true,(59293/500000)⟩⟩,
   .regular ⟨.polynomial 48,[2, 7, 441, 17, 39],⟨areaIndex (1,4,5),true,(161311/1000000)⟩⟩, .regular ⟨.polynomial 70,[3, 32, 439, 425, 397],⟨areaIndex (0,4,8),true,(1463/15625)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(1463/15625)⟩, ⟨areaIndex (1,4,5),true,(161311/1000000)⟩, ⟨areaIndex (1,3,9),true,(59293/500000)⟩,
   ⟨areaIndex (1,2,3),true,(62113/500000)⟩, ⟨areaIndex (0,1,4),true,(122173/1000000)⟩, ⟨areaIndex (0,5,9),true,(15419/62500)⟩,
   ⟨areaIndex (0,5,7),true,(15319/100000)⟩, ⟨areaIndex (0,3,5),true,(57573/250000)⟩, ⟨areaIndex (0,2,5),true,(38833/250000)⟩,
   ⟨areaIndex (3,4,5),true,(65161/200000)⟩, ⟨areaIndex (2,8,9),true,(311531/1000000)⟩, ⟨areaIndex (2,4,9),true,(181813/500000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 71,[0, 62, 440, 406, 35],⟨areaIndex (4,8,9),true,(78611/500000)⟩⟩, .regular ⟨.polynomial 49,[20, 407, 427, 24, 35],⟨areaIndex (3,4,8),true,(69977/500000)⟩⟩,
   .regular ⟨.polynomial 61,[16, 438, 13, 63, 434, 18, 400],⟨areaIndex (0,2,7),true,(141607/1000000)⟩⟩, .regular ⟨.polynomial 10,[409, 5, 407, 22, 2, 432, 29],⟨areaIndex (4,7,9),true,(146109/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[56, 423, 433, 22, 449, 18, 40],⟨areaIndex (0,1,7),true,(6613/40000)⟩⟩, .regular ⟨.polynomial 62,[12, 423, 415, 23, 33, 17, 42],⟨areaIndex (0,3,8),true,(162611/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[435, 17, 415, 20, 8, 425, 42],⟨areaIndex (1,7,9),true,(31383/250000)⟩⟩, .regular ⟨.polynomial 14,[53, 417, 413, 20, 433, 64, 404],⟨areaIndex (1,7,8),true,(1453/10000)⟩⟩,
   .regular ⟨.polynomial 63,[22, 417, 19, 437, 440, 31, 406],⟨areaIndex (2,3,7),true,(49049/500000)⟩⟩, .regular ⟨.polynomial 65,[60, 416, 21, 37, 27, 419, 50],⟨areaIndex (2,5,8),true,(169483/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[29, 414, 422, 2, 12, 416, 408],⟨areaIndex (3,7,8),true,(50109/500000)⟩⟩, .regular ⟨.polynomial 19,[6, 456, 440],⟨areaIndex (0,1,3),true,(14053/40000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(14053/40000)⟩, ⟨areaIndex (3,7,8),true,(50109/500000)⟩, ⟨areaIndex (2,5,8),true,(169483/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(49049/500000)⟩, ⟨areaIndex (1,7,8),true,(1453/10000)⟩, ⟨areaIndex (1,7,9),true,(31383/250000)⟩,
   ⟨areaIndex (0,3,8),true,(162611/1000000)⟩, ⟨areaIndex (0,1,7),true,(6613/40000)⟩, ⟨areaIndex (4,7,9),true,(146109/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(141607/1000000)⟩, ⟨areaIndex (3,4,8),true,(69977/500000)⟩, ⟨areaIndex (4,8,9),true,(78611/500000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 20,[9, 457, 3],⟨areaIndex (0,2,3),true,(66541/200000)⟩⟩, .regular ⟨.polynomial 21,[34, 13, 431],⟨areaIndex (0,2,4),true,(204597/500000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 14, 12],⟨areaIndex (0,3,4),true,(396197/1000000)⟩⟩, .regular ⟨.polynomial 72,[15, 35, 421],⟨areaIndex (0,4,7),true,(41437/125000)⟩⟩,
   .regular ⟨.polynomial 25,[442, 8, 422],⟨areaIndex (1,4,7),true,(3313/10000)⟩⟩, .regular ⟨.polynomial 26,[9, 10, 421],⟨areaIndex (1,8,9),true,(45479/125000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 437, 41],⟨areaIndex (2,3,4),true,(190349/500000)⟩⟩, .regular ⟨.polynomial 29,[437, 9, 426],⟨areaIndex (2,4,5),true,(355483/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5],⟨areaIndex (0,1,3),false,(603803/1000000)⟩⟩, .regular ⟨.polynomial 30,[9],⟨areaIndex (0,3,4),false,(25947/40000)⟩⟩,
   .regular ⟨.polynomial 31,[41],⟨areaIndex (0,1,4),false,(150083/500000)⟩⟩, .regular ⟨.polynomial 31,[27],⟨areaIndex (1,3,4),false,(877827/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(877827/1000000)⟩, ⟨areaIndex (0,1,4),false,(150083/500000)⟩, ⟨areaIndex (0,3,4),false,(25947/40000)⟩,
   ⟨areaIndex (0,1,3),false,(603803/1000000)⟩, ⟨areaIndex (2,4,5),true,(355483/1000000)⟩, ⟨areaIndex (2,3,4),true,(190349/500000)⟩,
   ⟨areaIndex (1,8,9),true,(45479/125000)⟩, ⟨areaIndex (1,4,7),true,(3313/10000)⟩, ⟨areaIndex (0,4,7),true,(41437/125000)⟩,
   ⟨areaIndex (0,3,4),true,(396197/1000000)⟩, ⟨areaIndex (0,2,4),true,(204597/500000)⟩, ⟨areaIndex (0,2,3),true,(66541/200000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.support 68 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [19, 48] ⟨areaIndex (0,1,9),true,(104831/1000000)⟩, .regular ⟨.polynomial 34,[6],⟨areaIndex (2,4,5),false,(309651/500000)⟩⟩,
   .regular ⟨.polynomial 34,[6],⟨areaIndex (2,3,4),false,(644517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[6, 456, 472, 22, 4, 5],⟨areaIndex (0,4,7),false,(99017/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[7, 457, 473, 23, 32, 4],⟨areaIndex (1,4,7),false,(294299/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[1, 435, 49, 29, 469, 25],⟨areaIndex (4,8,9),true,(78999/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[433, 0, 45, 30, 480, 44, 462],⟨areaIndex (1,2,8),true,(20469/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[57, 20, 23, 460, 463, 452, 41],⟨areaIndex (2,7,9),true,(62863/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[3, 438, 24, 458, 51, 55],⟨areaIndex (3,4,8),true,(35133/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[431, 3, 15, 459, 37, 473],⟨areaIndex (0,4,8),true,(46877/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[432, 4, 16, 460, 481, 477, 39],⟨areaIndex (0,5,8),true,(108983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[433, 5, 17, 461, 10, 438],⟨areaIndex (0,8,9),false,(122919/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(122919/200000)⟩, ⟨areaIndex (0,5,8),true,(108983/1000000)⟩, ⟨areaIndex (0,4,8),true,(46877/500000)⟩,
   ⟨areaIndex (3,4,8),true,(35133/250000)⟩, ⟨areaIndex (2,7,9),true,(62863/500000)⟩, ⟨areaIndex (1,2,8),true,(20469/100000)⟩,
   ⟨areaIndex (4,8,9),true,(78999/500000)⟩, ⟨areaIndex (1,4,7),false,(294299/500000)⟩, ⟨areaIndex (0,4,7),false,(99017/200000)⟩,
   ⟨areaIndex (2,3,4),false,(644517/1000000)⟩, ⟨areaIndex (2,4,5),false,(309651/500000)⟩, ⟨areaIndex (0,1,9),true,(104831/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[434, 6, 18, 462, 12, 38],⟨areaIndex (1,3,8),false,(309561/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[435, 7, 19, 463, 435],⟨areaIndex (1,8,9),false,(643307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,9, true⟩,[0, 442, 31, 30, 13, 2],⟨areaIndex (0,7,9),false,(5809/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[1, 443, 32, 31, 58, 6, 451],⟨areaIndex (3,4,7),true,(95001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[437, 447, 450, 7, 27, 26, 48],⟨areaIndex (0,2,8),true,(28/125)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[438, 448, 451, 8, 486, 25, 47],⟨areaIndex (0,7,8),true,(7273/50000)⟩⟩,
   .regular ⟨.polynomial 35,[31, 448],⟨areaIndex (1,3,4),true,(175017/250000)⟩⟩, .regular ⟨.polynomial 37,[2, 9, 461],⟨areaIndex (0,2,4),true,(205377/500000)⟩⟩,
   .regular ⟨.polynomial 57,[38, 10, 11],⟨areaIndex (0,3,4),true,(396897/1000000)⟩⟩, .regular ⟨.polynomial 38,[11, 3, 451],⟨areaIndex (0,4,7),true,(166107/500000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 482, 450],⟨areaIndex (0,8,9),true,(16573/50000)⟩⟩, .regular ⟨.polynomial 40,[16, 473, 465],⟨areaIndex (1,2,4),true,(39069/100000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(39069/100000)⟩, ⟨areaIndex (0,8,9),true,(16573/50000)⟩, ⟨areaIndex (0,4,7),true,(166107/500000)⟩,
   ⟨areaIndex (0,3,4),true,(396897/1000000)⟩, ⟨areaIndex (0,2,4),true,(205377/500000)⟩, ⟨areaIndex (1,3,4),true,(175017/250000)⟩,
   ⟨areaIndex (0,7,8),true,(7273/50000)⟩, ⟨areaIndex (0,2,8),true,(28/125)⟩, ⟨areaIndex (3,4,7),true,(95001/500000)⟩,
   ⟨areaIndex (0,7,9),false,(5809/15625)⟩, ⟨areaIndex (1,8,9),false,(643307/1000000)⟩, ⟨areaIndex (1,3,8),false,(309561/500000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 42,[39, 467, 8],⟨areaIndex (2,3,4),true,(3811/10000)⟩⟩, .regular ⟨.polynomial 43,[468, 17, 45],⟨areaIndex (2,4,9),true,(72967/200000)⟩⟩,
   .regular ⟨.polynomial 44,[466, 18, 454],⟨areaIndex (2,8,9),true,(155863/500000)⟩⟩, .regular ⟨.polynomial 2,[18, 461, 458],⟨areaIndex (3,4,5),true,(81633/250000)⟩⟩,
   .regular ⟨.polynomial 45,[502, 495, 499, 8, 29],⟨areaIndex (0,2,5),true,(156077/1000000)⟩⟩, .regular ⟨.polynomial 58,[41, 496, 500, 8, 30],⟨areaIndex (0,3,5),true,(11591/50000)⟩⟩,
   .regular ⟨.polynomial 69,[501, 8, 49, 497, 31],⟨areaIndex (0,5,7),true,(154151/1000000)⟩⟩, .regular ⟨.polynomial 46,[502, 495, 30, 498, 32],⟨areaIndex (0,5,9),true,(99/400)⟩⟩,
   .regular ⟨.polynomial 60,[44, 57, 503, 13, 455],⟨areaIndex (0,1,4),true,(122987/1000000)⟩⟩, .regular ⟨.polynomial 4,[9, 59, 489, 14, 455],⟨areaIndex (1,2,3),true,(124607/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 470, 15, 479, 31],⟨areaIndex (1,3,9),true,(23799/200000)⟩⟩, .regular ⟨.polynomial 48,[2, 7, 502, 16, 37],⟨areaIndex (1,4,5),true,(162277/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(162277/1000000)⟩, ⟨areaIndex (1,3,9),true,(23799/200000)⟩, ⟨areaIndex (1,2,3),true,(124607/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(122987/1000000)⟩, ⟨areaIndex (0,5,9),true,(99/400)⟩, ⟨areaIndex (0,5,7),true,(154151/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(11591/50000)⟩, ⟨areaIndex (0,2,5),true,(156077/1000000)⟩, ⟨areaIndex (3,4,5),true,(81633/250000)⟩,
   ⟨areaIndex (2,8,9),true,(155863/500000)⟩, ⟨areaIndex (2,4,9),true,(72967/200000)⟩, ⟨areaIndex (2,3,4),true,(3811/10000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 70,[3, 30, 500, 486, 458],⟨areaIndex (0,4,8),true,(46949/500000)⟩⟩, .regular ⟨.polynomial 71,[0, 57, 501, 467, 33],⟨areaIndex (4,8,9),true,(39519/250000)⟩⟩,
   .regular ⟨.polynomial 49,[19, 468, 488, 22, 33],⟨areaIndex (3,4,8),true,(140633/1000000)⟩⟩, .regular ⟨.polynomial 73,[46, 57, 469, 51, 489, 508, 41],⟨areaIndex (1,7,8),true,(146753/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[16, 500, 14, 59, 496, 18, 462],⟨areaIndex (0,2,7),true,(7131/50000)⟩⟩, .regular ⟨.polynomial 10,[471, 6, 469, 22, 3, 494, 28],⟨areaIndex (4,7,9),true,(73389/500000)⟩⟩,
   .regular ⟨.polynomial 52,[54, 485, 495, 22, 511, 18, 39],⟨areaIndex (0,1,7),true,(166337/1000000)⟩⟩, .regular ⟨.polynomial 62,[13, 485, 477, 23, 32, 18, 41],⟨areaIndex (0,3,8),true,(163559/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[497, 18, 477, 20, 9, 487, 41],⟨areaIndex (1,7,9),true,(31547/250000)⟩⟩, .regular ⟨.polynomial 63,[21, 478, 19, 498, 501, 29, 467],⟨areaIndex (2,3,7),true,(49163/500000)⟩⟩,
   .regular ⟨.polynomial 65,[57, 477, 21, 35, 26, 480, 48],⟨areaIndex (2,5,8),true,(170617/1000000)⟩⟩, .regular ⟨.polynomial 17,[28, 475, 483, 7, 12, 477, 469],⟨areaIndex (3,7,8),true,(25109/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(25109/250000)⟩, ⟨areaIndex (2,5,8),true,(170617/1000000)⟩, ⟨areaIndex (2,3,7),true,(49163/500000)⟩,
   ⟨areaIndex (1,7,9),true,(31547/250000)⟩, ⟨areaIndex (0,3,8),true,(163559/1000000)⟩, ⟨areaIndex (0,1,7),true,(166337/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(73389/500000)⟩, ⟨areaIndex (0,2,7),true,(7131/50000)⟩, ⟨areaIndex (1,7,8),true,(146753/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(140633/1000000)⟩, ⟨areaIndex (4,8,9),true,(39519/250000)⟩, ⟨areaIndex (0,4,8),true,(46949/500000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 19,[5, 517, 501],⟨areaIndex (0,1,3),true,(352337/1000000)⟩⟩, .regular ⟨.polynomial 20,[8, 518, 3],⟨areaIndex (0,2,3),true,(166973/500000)⟩⟩,
   .regular ⟨.polynomial 21,[33, 13, 492],⟨areaIndex (0,2,4),true,(205449/500000)⟩⟩, .regular ⟨.polynomial 22,[7, 14, 12],⟨areaIndex (0,3,4),true,(39809/100000)⟩⟩,
   .regular ⟨.polynomial 72,[15, 34, 482],⟨areaIndex (0,4,7),true,(166179/500000)⟩⟩, .regular ⟨.polynomial 25,[503, 13, 483],⟨areaIndex (1,4,7),true,(332753/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 9, 482],⟨areaIndex (1,8,9),true,(365941/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 498, 39],⟨areaIndex (2,3,4),true,(23833/62500)⟩⟩,
   .regular ⟨.polynomial 29,[498, 9, 487],⟨areaIndex (2,4,5),true,(356617/1000000)⟩⟩, .regular ⟨.polynomial 30,[5],⟨areaIndex (0,1,3),false,(60191/100000)⟩⟩,
   .regular ⟨.polynomial 30,[9],⟨areaIndex (0,3,4),false,(647663/1000000)⟩⟩, .regular ⟨.polynomial 31,[40],⟨areaIndex (0,1,4),false,(74983/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(74983/250000)⟩, ⟨areaIndex (0,3,4),false,(647663/1000000)⟩, ⟨areaIndex (0,1,3),false,(60191/100000)⟩,
   ⟨areaIndex (2,4,5),true,(356617/1000000)⟩, ⟨areaIndex (2,3,4),true,(23833/62500)⟩, ⟨areaIndex (1,8,9),true,(365941/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(332753/1000000)⟩, ⟨areaIndex (0,4,7),true,(166179/500000)⟩, ⟨areaIndex (0,3,4),true,(39809/100000)⟩,
   ⟨areaIndex (0,2,4),true,(205449/500000)⟩, ⟨areaIndex (0,2,3),true,(166973/500000)⟩, ⟨areaIndex (0,1,3),true,(352337/1000000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 31,[27],⟨areaIndex (1,3,4),false,(877013/1000000)⟩⟩, .support 68 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [18, 46] ⟨areaIndex (0,1,9),true,(105887/1000000)⟩,
   .regular ⟨.polynomial 34,[6],⟨areaIndex (2,4,5),false,(38667/62500)⟩⟩, .regular ⟨.polynomial 34,[6],⟨areaIndex (2,3,4),false,(643383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[6, 517, 533, 21, 4, 5],⟨areaIndex (0,4,7),false,(493867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[7, 518, 534, 22, 32, 4],⟨areaIndex (1,4,7),false,(587/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[1, 496, 48, 29, 534, 502, 499],⟨areaIndex (3,8,9),true,(5121/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[2, 497, 49, 30, 531, 25],⟨areaIndex (4,8,9),true,(158593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[495, 0, 45, 31, 542, 44, 524],⟨areaIndex (1,2,8),true,(20511/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[56, 21, 29, 522, 525, 514, 42],⟨areaIndex (2,7,9),true,(25171/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[4, 500, 30, 520, 51, 54],⟨areaIndex (3,4,8),true,(17627/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[493, 3, 16, 521, 38, 535],⟨areaIndex (0,4,8),true,(4699/50000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(4699/50000)⟩, ⟨areaIndex (3,4,8),true,(17627/125000)⟩, ⟨areaIndex (2,7,9),true,(25171/200000)⟩,
   ⟨areaIndex (1,2,8),true,(20511/100000)⟩, ⟨areaIndex (4,8,9),true,(158593/1000000)⟩, ⟨areaIndex (3,8,9),true,(5121/40000)⟩,
   ⟨areaIndex (1,4,7),false,(587/1000)⟩, ⟨areaIndex (0,4,7),false,(493867/1000000)⟩, ⟨areaIndex (2,3,4),false,(643383/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(38667/62500)⟩, ⟨areaIndex (0,1,9),true,(105887/1000000)⟩, ⟨areaIndex (1,3,4),false,(877013/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[494, 4, 17, 522, 543, 539, 40],⟨areaIndex (0,5,8),true,(54533/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[495, 5, 18, 523, 11, 500],⟨areaIndex (0,8,9),false,(613753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[496, 6, 19, 524, 13, 39],⟨areaIndex (1,3,8),false,(617911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[497, 7, 20, 525, 497],⟨areaIndex (1,8,9),false,(80339/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,9, true⟩,[0, 504, 31, 36, 14, 2],⟨areaIndex (0,7,9),false,(369481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[1, 505, 32, 37, 58, 6, 513],⟨areaIndex (3,4,7),true,(190269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[499, 509, 512, 7, 28, 27, 49],⟨areaIndex (0,2,8),true,(224977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[500, 510, 513, 8, 548, 26, 48],⟨areaIndex (0,7,8),true,(145879/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[32, 510],⟨areaIndex (1,3,4),true,(350143/500000)⟩⟩, .regular ⟨.polynomial 37,[2, 9, 523],⟨areaIndex (0,2,4),true,(411957/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[38, 10, 11],⟨areaIndex (0,3,4),true,(79711/200000)⟩⟩, .regular ⟨.polynomial 38,[11, 3, 513],⟨areaIndex (0,4,7),true,(332859/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(332859/1000000)⟩, ⟨areaIndex (0,3,4),true,(79711/200000)⟩, ⟨areaIndex (0,2,4),true,(411957/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(350143/500000)⟩, ⟨areaIndex (0,7,8),true,(145879/1000000)⟩, ⟨areaIndex (0,2,8),true,(224977/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(190269/1000000)⟩, ⟨areaIndex (0,7,9),false,(369481/1000000)⟩, ⟨areaIndex (1,8,9),false,(80339/125000)⟩,
   ⟨areaIndex (1,3,8),false,(617911/1000000)⟩, ⟨areaIndex (0,8,9),false,(613753/1000000)⟩, ⟨areaIndex (0,5,8),true,(54533/500000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 39,[4, 544, 512],⟨areaIndex (0,8,9),true,(331879/1000000)⟩⟩, .regular ⟨.polynomial 40,[16, 535, 527],⟨areaIndex (1,2,4),true,(39111/100000)⟩⟩,
   .regular ⟨.polynomial 42,[40, 529, 8],⟨areaIndex (2,3,4),true,(76319/200000)⟩⟩, .regular ⟨.polynomial 43,[530, 17, 45],⟨areaIndex (2,4,9),true,(365633/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[528, 18, 516],⟨areaIndex (2,8,9),true,(62371/200000)⟩⟩, .regular ⟨.polynomial 2,[18, 523, 520],⟨areaIndex (3,4,5),true,(40877/125000)⟩⟩,
   .regular ⟨.polynomial 45,[564, 557, 561, 8, 30],⟨areaIndex (0,2,5),true,(39143/250000)⟩⟩, .regular ⟨.polynomial 58,[42, 558, 562, 8, 31],⟨areaIndex (0,3,5),true,(232829/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[563, 8, 49, 559, 32],⟨areaIndex (0,5,7),true,(30957/200000)⟩⟩, .regular ⟨.polynomial 46,[564, 557, 31, 560, 33],⟨areaIndex (0,5,9),true,(248021/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[45, 58, 565, 13, 517],⟨areaIndex (0,1,4),true,(30879/250000)⟩⟩, .regular ⟨.polynomial 4,[9, 60, 551, 14, 517],⟨areaIndex (1,2,3),true,(1951/15625)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(1951/15625)⟩, ⟨areaIndex (0,1,4),true,(30879/250000)⟩, ⟨areaIndex (0,5,9),true,(248021/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(30957/200000)⟩, ⟨areaIndex (0,3,5),true,(232829/1000000)⟩, ⟨areaIndex (0,2,5),true,(39143/250000)⟩,
   ⟨areaIndex (3,4,5),true,(40877/125000)⟩, ⟨areaIndex (2,8,9),true,(62371/200000)⟩, ⟨areaIndex (2,4,9),true,(365633/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(76319/200000)⟩, ⟨areaIndex (1,2,4),true,(39111/100000)⟩, ⟨areaIndex (0,8,9),true,(331879/1000000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 47,[0, 532, 15, 541, 32],⟨areaIndex (1,3,9),true,(59637/500000)⟩⟩, .regular ⟨.polynomial 48,[2, 7, 564, 16, 38],⟨areaIndex (1,4,5),true,(162921/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[3, 30, 562, 548, 520],⟨areaIndex (0,4,8),true,(94073/1000000)⟩⟩, .regular ⟨.polynomial 71,[0, 57, 563, 529, 34],⟨areaIndex (4,8,9),true,(31729/200000)⟩⟩,
   .regular ⟨.polynomial 49,[19, 530, 550, 22, 34],⟨areaIndex (3,4,8),true,(141093/1000000)⟩⟩, .regular ⟨.polynomial 73,[47, 57, 531, 52, 551, 570, 42],⟨areaIndex (1,7,8),true,(147979/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[16, 562, 14, 59, 558, 18, 524],⟨areaIndex (0,2,7),true,(35823/250000)⟩⟩, .regular ⟨.polynomial 10,[533, 6, 531, 22, 3, 556, 28],⟨areaIndex (4,7,9),true,(73613/500000)⟩⟩,
   .regular ⟨.polynomial 52,[55, 547, 557, 22, 573, 18, 40],⟨areaIndex (0,1,7),true,(167011/1000000)⟩⟩, .regular ⟨.polynomial 62,[13, 547, 539, 23, 32, 18, 42],⟨areaIndex (0,3,8),true,(164197/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[559, 18, 539, 20, 9, 549, 42],⟨areaIndex (1,7,9),true,(63313/500000)⟩⟩, .regular ⟨.polynomial 63,[21, 540, 19, 560, 563, 29, 529],⟨areaIndex (2,3,7),true,(98481/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(98481/1000000)⟩, ⟨areaIndex (1,7,9),true,(63313/500000)⟩, ⟨areaIndex (0,3,8),true,(164197/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(167011/1000000)⟩, ⟨areaIndex (4,7,9),true,(73613/500000)⟩, ⟨areaIndex (0,2,7),true,(35823/250000)⟩,
   ⟨areaIndex (1,7,8),true,(147979/1000000)⟩, ⟨areaIndex (3,4,8),true,(141093/1000000)⟩, ⟨areaIndex (4,8,9),true,(31729/200000)⟩,
   ⟨areaIndex (0,4,8),true,(94073/1000000)⟩, ⟨areaIndex (1,4,5),true,(162921/1000000)⟩, ⟨areaIndex (1,3,9),true,(59637/500000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 65,[58, 539, 21, 35, 26, 542, 49],⟨areaIndex (2,5,8),true,(85683/500000)⟩⟩, .regular ⟨.polynomial 17,[28, 537, 545, 7, 12, 539, 531],⟨areaIndex (3,7,8),true,(20123/200000)⟩⟩,
   .regular ⟨.polynomial 18,[29, 538, 56, 43, 563, 10, 34],⟨areaIndex (3,4,7),true,(190569/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 580, 564],⟨areaIndex (0,1,3),true,(353011/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 581, 4],⟨areaIndex (0,2,3),true,(334773/1000000)⟩⟩, .regular ⟨.polynomial 21,[34, 14, 555],⟨areaIndex (0,2,4),true,(8241/20000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 15, 13],⟨areaIndex (0,3,4),true,(399363/1000000)⟩⟩, .regular ⟨.polynomial 72,[16, 35, 545],⟨areaIndex (0,4,7),true,(41619/125000)⟩⟩,
   .regular ⟨.polynomial 25,[566, 14, 546],⟨areaIndex (1,4,7),true,(333979/1000000)⟩⟩, .regular ⟨.polynomial 26,[15, 10, 545],⟨areaIndex (1,8,9),true,(73521/200000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 561, 7],⟨areaIndex (2,3,4),true,(7641/20000)⟩⟩, .regular ⟨.polynomial 29,[561, 10, 550],⟨areaIndex (2,4,5),true,(178683/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(178683/500000)⟩, ⟨areaIndex (2,3,4),true,(7641/20000)⟩, ⟨areaIndex (1,8,9),true,(73521/200000)⟩,
   ⟨areaIndex (1,4,7),true,(333979/1000000)⟩, ⟨areaIndex (0,4,7),true,(41619/125000)⟩, ⟨areaIndex (0,3,4),true,(399363/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(8241/20000)⟩, ⟨areaIndex (0,2,3),true,(334773/1000000)⟩, ⟨areaIndex (0,1,3),true,(353011/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(190569/1000000)⟩, ⟨areaIndex (3,7,8),true,(20123/200000)⟩, ⟨areaIndex (2,5,8),true,(85683/500000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 30,[5],⟨areaIndex (0,1,3),false,(600637/1000000)⟩⟩, .regular ⟨.polynomial 30,[9],⟨areaIndex (0,3,4),false,(646989/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[41],⟨areaIndex (0,1,4),false,(149857/500000)⟩⟩, .regular ⟨.polynomial 31,[28],⟨areaIndex (1,3,4),false,(219121/250000)⟩⟩,
   .support 68 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [19, 47] ⟨areaIndex (0,1,9),true,(10669/100000)⟩, .regular ⟨.polynomial 34,[6],⟨areaIndex (2,4,5),false,(12359/20000)⟩⟩,
   .regular ⟨.polynomial 34,[6],⟨areaIndex (2,3,4),false,(321317/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[6, 580, 596, 22, 4, 5],⟨areaIndex (0,4,7),false,(246521/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[7, 581, 597, 23, 33, 4],⟨areaIndex (1,4,7),false,(292969/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[1, 559, 49, 30, 597, 565, 562],⟨areaIndex (3,8,9),true,(32021/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[2, 560, 50, 31, 594, 26],⟨areaIndex (4,8,9),true,(39749/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[558, 0, 46, 32, 605, 45, 587],⟨areaIndex (1,2,8),true,(20541/100000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(20541/100000)⟩, ⟨areaIndex (4,8,9),true,(39749/250000)⟩, ⟨areaIndex (3,8,9),true,(32021/250000)⟩,
   ⟨areaIndex (1,4,7),false,(292969/500000)⟩, ⟨areaIndex (0,4,7),false,(246521/500000)⟩, ⟨areaIndex (2,3,4),false,(321317/500000)⟩,
   ⟨areaIndex (2,4,5),false,(12359/20000)⟩, ⟨areaIndex (0,1,9),true,(10669/100000)⟩, ⟨areaIndex (1,3,4),false,(219121/250000)⟩,
   ⟨areaIndex (0,1,4),false,(149857/500000)⟩, ⟨areaIndex (0,3,4),false,(646989/1000000)⟩, ⟨areaIndex (0,1,3),false,(600637/1000000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[57, 22, 30, 585, 588, 577, 43],⟨areaIndex (2,7,9),true,(125939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[4, 563, 31, 583, 52, 22],⟨areaIndex (3,4,8),true,(35349/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[556, 3, 16, 584, 39, 598],⟨areaIndex (0,4,8),true,(94129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[557, 4, 17, 585, 606, 602, 41],⟨areaIndex (0,5,8),true,(341/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[558, 5, 18, 586, 12, 39],⟨areaIndex (1,3,8),false,(617107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[559, 6, 19, 587, 559],⟨areaIndex (1,8,9),false,(642309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[559, 569, 572, 4, 25, 24, 47],⟨areaIndex (0,2,8),true,(225629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[560, 570, 573, 5, 608, 23, 46],⟨areaIndex (0,7,8),true,(146167/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[30, 570],⟨areaIndex (1,3,4),true,(140093/200000)⟩⟩, .regular ⟨.polynomial 37,[2, 6, 583],⟨areaIndex (0,2,4),true,(206379/500000)⟩⟩,
   .regular ⟨.polynomial 57,[36, 7, 8],⟨areaIndex (0,3,4),true,(199861/500000)⟩⟩, .regular ⟨.polynomial 40,[11, 593, 585],⟨areaIndex (1,2,4),true,(39141/100000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(39141/100000)⟩, ⟨areaIndex (0,3,4),true,(199861/500000)⟩, ⟨areaIndex (0,2,4),true,(206379/500000)⟩,
   ⟨areaIndex (1,3,4),true,(140093/200000)⟩, ⟨areaIndex (0,7,8),true,(146167/1000000)⟩, ⟨areaIndex (0,2,8),true,(225629/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(642309/1000000)⟩, ⟨areaIndex (1,3,8),false,(617107/1000000)⟩, ⟨areaIndex (0,5,8),true,(341/3125)⟩,
   ⟨areaIndex (0,4,8),true,(94129/1000000)⟩, ⟨areaIndex (3,4,8),true,(35349/250000)⟩, ⟨areaIndex (2,7,9),true,(125939/1000000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 43,[587, 11, 40],⟨areaIndex (2,4,9),true,(73233/200000)⟩⟩, .regular ⟨.polynomial 45,[619, 612, 616, 3, 22],⟨areaIndex (0,2,5),true,(78467/500000)⟩⟩,
   .regular ⟨.polynomial 58,[34, 613, 617, 3, 23],⟨areaIndex (0,3,5),true,(233569/1000000)⟩⟩, .regular ⟨.polynomial 46,[618, 611, 22, 614, 24],⟨areaIndex (0,5,9),true,(4969/20000)⟩⟩,
   .regular ⟨.polynomial 60,[36, 50, 619, 7, 571],⟨areaIndex (0,1,4),true,(123873/1000000)⟩⟩, .regular ⟨.polynomial 4,[5, 52, 605, 8, 571],⟨areaIndex (1,2,3),true,(31261/250000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 586, 9, 595, 23],⟨areaIndex (1,3,9),true,(23893/200000)⟩⟩, .regular ⟨.polynomial 70,[2, 20, 615, 601, 573],⟨areaIndex (0,4,8),true,(94193/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[0, 48, 616, 582, 24],⟨areaIndex (4,8,9),true,(19879/125000)⟩⟩, .regular ⟨.polynomial 49,[12, 583, 603, 42, 24],⟨areaIndex (3,4,8),true,(8839/62500)⟩⟩,
   .regular ⟨.polynomial 73,[37, 48, 584, 42, 604, 623, 32],⟨areaIndex (1,7,8),true,(14887/100000)⟩⟩, .regular ⟨.polynomial 10,[585, 4, 583, 14, 2, 608, 18],⟨areaIndex (4,7,9),true,(36883/250000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(36883/250000)⟩, ⟨areaIndex (1,7,8),true,(14887/100000)⟩, ⟨areaIndex (3,4,8),true,(8839/62500)⟩,
   ⟨areaIndex (4,8,9),true,(19879/125000)⟩, ⟨areaIndex (0,4,8),true,(94193/1000000)⟩, ⟨areaIndex (1,3,9),true,(23893/200000)⟩,
   ⟨areaIndex (1,2,3),true,(31261/250000)⟩, ⟨areaIndex (0,1,4),true,(123873/1000000)⟩, ⟨areaIndex (0,5,9),true,(4969/20000)⟩,
   ⟨areaIndex (0,3,5),true,(233569/1000000)⟩, ⟨areaIndex (0,2,5),true,(78467/500000)⟩, ⟨areaIndex (2,4,9),true,(73233/200000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 52,[44, 599, 609, 14, 625, 12, 29],⟨areaIndex (0,1,7),true,(167463/1000000)⟩⟩, .regular ⟨.polynomial 62,[10, 599, 591, 15, 21, 38, 31],⟨areaIndex (0,3,8),true,(82367/500000)⟩⟩,
   .regular ⟨.polynomial 53,[611, 13, 591, 14, 7, 601, 31],⟨areaIndex (1,7,9),true,(63461/500000)⟩⟩, .regular ⟨.polynomial 18,[18, 587, 42, 29, 612, 6, 21],⟨areaIndex (3,4,7),true,(95523/500000)⟩⟩,
   .regular ⟨.polynomial 19,[3, 629, 613],⟨areaIndex (0,1,3),true,(353463/1000000)⟩⟩, .regular ⟨.polynomial 22,[3, 9, 7],⟨areaIndex (0,3,4),true,(400351/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[10, 22, 592],⟨areaIndex (0,4,7),true,(4167/12500)⟩⟩, .regular ⟨.polynomial 25,[613, 8, 593],⟨areaIndex (1,4,7),true,(33487/100000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 5, 592],⟨areaIndex (1,8,9),true,(46099/125000)⟩⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (0,1,3),false,(599649/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5],⟨areaIndex (0,3,4),false,(646537/1000000)⟩⟩, .regular ⟨.polynomial 31,[26],⟨areaIndex (0,1,4),false,(59907/200000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(59907/200000)⟩, ⟨areaIndex (0,3,4),false,(646537/1000000)⟩, ⟨areaIndex (0,1,3),false,(599649/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(46099/125000)⟩, ⟨areaIndex (1,4,7),true,(33487/100000)⟩, ⟨areaIndex (0,4,7),true,(4167/12500)⟩,
   ⟨areaIndex (0,3,4),true,(400351/1000000)⟩, ⟨areaIndex (0,1,3),true,(353463/1000000)⟩, ⟨areaIndex (3,4,7),true,(95523/500000)⟩,
   ⟨areaIndex (1,7,9),true,(63461/500000)⟩, ⟨areaIndex (0,3,8),true,(82367/500000)⟩, ⟨areaIndex (0,1,7),true,(167463/1000000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[2, 621, 637, 11, 0, 1],⟨areaIndex (0,4,7),false,(492449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[0, 599, 29, 17, 633, 13],⟨areaIndex (4,8,9),true,(79641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[597, 14, 630, 7, 644, 26, 626],⟨areaIndex (1,2,7),true,(124531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[593, 1, 6, 621, 642, 638, 23],⟨areaIndex (0,5,8),true,(21833/200000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(21833/200000)⟩, ⟨areaIndex (1,2,7),true,(124531/1000000)⟩, ⟨areaIndex (4,8,9),true,(79641/500000)⟩,
   ⟨areaIndex (0,4,7),false,(492449/1000000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(78467/500000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,8),true,(21833/200000)⟩, ⟨areaIndex (0,5,9),true,(4969/20000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(39141/100000)⟩, ⟨areaIndex (1,2,7),true,(124531/1000000)⟩, ⟨areaIndex (1,3,4),true,(140093/200000)⟩,
   ⟨areaIndex (1,4,7),true,(33487/100000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(63461/500000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(95523/500000)⟩]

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
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hb46 := replayFast_sound hs hx hr hb45 steps45_checked
  have hb47 := replayFast_sound hs hx hr hb46 steps46_checked
  have hb48 := replayFast_sound hs hx hr hb47 steps47_checked
  have hb49 := replayFast_sound hs hx hr hb48 steps48_checked
  have hb50 := replayFast_sound hs hx hr hb49 steps49_checked
  have hsub : exported.all (state49.contains) = true := by decide +kernel
  intro e he
  exact hb50 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpmmmStage0
