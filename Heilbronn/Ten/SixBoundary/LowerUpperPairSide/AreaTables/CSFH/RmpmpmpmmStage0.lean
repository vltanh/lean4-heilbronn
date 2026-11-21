module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmpmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((249829/1000000),(907/1000)), ((119863/1000000),(807987/1000000)), ((21133/200000),(788577/1000000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(119149/157000))]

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
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false, Bracket.fact (0,8,9) false,
   Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation2 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 3 5 0 2 4 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 4 9 0 3 5 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 5 8 0 3 4 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .affine (0,2,4,8)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,3,4,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (2,4,5,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,4,7,9)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (4,5,8,9)

def clause12 : Clause := [(relation12.index facts false).getD []]

def terms13 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (0,1,3) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (0,2,4) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,4,7) 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (0,8,9) 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (2,3,4) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,8,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (4,5,7) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 0 4 2 3 5 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 1 3 0 2 4 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 3 8 0 4 5 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 4 7 1 2 3 5

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,2,3,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,3,4,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def terms34 : SignedPoly := [((-1),[(0,4,7),(0,1,4)]), ((1023/1000),[(0,4,7)]), ((-1023/1000),[(1,4,7)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation35 : Relation := .fan (1,3,4) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,4,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   clause13_holds S hbox hs,
   clause14_holds S hbox hs,
   clause15_holds S hbox hs,
   clause16_holds S hbox hs,
   clause17_holds S hbox hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 36, 8],⟨areaIndex (0,4,7),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 42, 8],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[43, 10, 42, 11, 1],⟨areaIndex (4,8,9),true,(105441/1000000)⟩⟩, .regular ⟨.polynomial 3,[29, 13, 25, 16, 4],⟨areaIndex (2,5,8),true,(13833/125000)⟩⟩,
   .regular ⟨.polynomial 4,[44, 10, 40, 1, 2],⟨areaIndex (4,7,9),true,(26777/250000)⟩⟩, .regular ⟨.polynomial 5,[53, 18, 25, 51, 46, 31, 6],⟨areaIndex (0,2,8),true,(125473/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[52, 3, 19, 46, 44, 20, 6],⟨areaIndex (0,3,8),true,(24553/250000)⟩⟩, .regular ⟨.polynomial 7,[21, 45, 47, 20, 51, 17, 12],⟨areaIndex (5,8,9),true,(14599/125000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 49, 28],⟨areaIndex (0,2,4),true,(311473/1000000)⟩⟩, .regular ⟨.polynomial 9,[2, 50, 24],⟨areaIndex (0,3,4),true,(71053/250000)⟩⟩,
   .regular ⟨.polynomial 10,[30, 6, 20],⟨areaIndex (2,4,5),true,(37083/125000)⟩⟩, .regular ⟨.polynomial 11,[32, 29, 6],⟨areaIndex (2,4,9),true,(73277/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(73277/250000)⟩, ⟨areaIndex (2,4,5),true,(37083/125000)⟩, ⟨areaIndex (0,3,4),true,(71053/250000)⟩,
   ⟨areaIndex (0,2,4),true,(311473/1000000)⟩, ⟨areaIndex (5,8,9),true,(14599/125000)⟩, ⟨areaIndex (0,3,8),true,(24553/250000)⟩,
   ⟨areaIndex (0,2,8),true,(125473/1000000)⟩, ⟨areaIndex (4,7,9),true,(26777/250000)⟩, ⟨areaIndex (2,5,8),true,(13833/125000)⟩,
   ⟨areaIndex (4,8,9),true,(105441/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,4,7),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[22, 9, 4],⟨areaIndex (4,5,9),true,(315233/1000000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,3),false,(178947/250000)⟩⟩,
   .regular ⟨.polynomial 13,[68],⟨areaIndex (0,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 14,[46],⟨areaIndex (0,1,4),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 15,[5],⟨areaIndex (2,4,9),false,(87917/125000)⟩⟩, .regular ⟨.polynomial 15,[5],⟨areaIndex (2,4,5),false,(176723/250000)⟩⟩,
   .regular ⟨.polynomial 16,[5],⟨areaIndex (2,5,9),false,(684767/1000000)⟩⟩, .regular ⟨.polynomial 17,[33],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[36],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 19,[10],⟨areaIndex (2,3,4),false,(87917/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[8, 51, 67, 73, 6, 7],⟨areaIndex (0,4,7),false,(627323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[8, 38, 64, 16, 9, 25],⟨areaIndex (1,3,8),false,(30237/40000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(30237/40000)⟩, ⟨areaIndex (0,4,7),false,(627323/1000000)⟩, ⟨areaIndex (2,3,4),false,(87917/125000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,5,9),false,(684767/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(176723/250000)⟩, ⟨areaIndex (2,4,9),false,(87917/125000)⟩, ⟨areaIndex (0,1,4),false,(721/1000)⟩,
   ⟨areaIndex (0,3,4),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(178947/250000)⟩, ⟨areaIndex (4,5,9),true,(315233/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[28, 35, 60, 69, 62, 37, 16],⟨areaIndex (5,7,8),true,(95811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[2, 34, 62, 66, 69, 39, 36],⟨areaIndex (3,8,9),true,(60287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[3, 35, 63, 67, 66, 21],⟨areaIndex (4,8,9),true,(118763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[30, 0, 62, 68, 30],⟨areaIndex (0,8,9),false,(334187/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[0, 34, 64, 65, 18, 43, 42],⟨areaIndex (3,4,7),true,(23921/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[1, 35, 65, 66, 69, 2],⟨areaIndex (4,7,9),true,(11309/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[6, 42, 58, 59, 62, 53, 47],⟨areaIndex (2,7,9),true,(115883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[9, 2, 52, 56, 86, 85, 84],⟨areaIndex (0,1,7),true,(14909/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[14, 42, 28, 52, 15, 13],⟨areaIndex (2,8,9),false,(608361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 39, 2, 52, 60, 48, 47],⟨areaIndex (3,4,7),true,(121433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[35, 44, 47, 49, 88, 87, 86],⟨areaIndex (0,1,8),true,(124639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[36, 45, 48, 50, 84, 26, 82],⟨areaIndex (0,2,8),true,(157407/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(157407/1000000)⟩, ⟨areaIndex (0,1,8),true,(124639/1000000)⟩, ⟨areaIndex (3,4,7),true,(121433/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(608361/1000000)⟩, ⟨areaIndex (0,1,7),true,(14909/125000)⟩, ⟨areaIndex (2,7,9),true,(115883/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(11309/100000)⟩, ⟨areaIndex (3,4,7),true,(23921/200000)⟩, ⟨areaIndex (0,8,9),false,(334187/500000)⟩,
   ⟨areaIndex (4,8,9),true,(118763/1000000)⟩, ⟨areaIndex (3,8,9),true,(60287/500000)⟩, ⟨areaIndex (5,7,8),true,(95811/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[37, 46, 49, 51, 81, 78, 75],⟨areaIndex (0,7,8),true,(61309/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[38, 47, 50, 52, 15, 16],⟨areaIndex (2,3,8),false,(301689/500000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 83, 67],⟨areaIndex (0,1,3),true,(38159/125000)⟩⟩, .regular ⟨.polynomial 21,[3, 80, 59],⟨areaIndex (0,2,4),true,(343407/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[81, 3, 49],⟨areaIndex (0,4,7),true,(154309/500000)⟩⟩, .regular ⟨.polynomial 23,[4, 77, 47],⟨areaIndex (0,8,9),true,(154309/500000)⟩⟩,
   .regular ⟨.polynomial 24,[67, 63, 8],⟨areaIndex (2,3,4),true,(307433/1000000)⟩⟩, .regular ⟨.polynomial 25,[62, 12, 49],⟨areaIndex (2,8,9),true,(301883/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[54, 53, 19],⟨areaIndex (4,5,7),true,(281811/1000000)⟩⟩, .regular ⟨.polynomial 27,[97, 85, 95, 88, 29],⟨areaIndex (0,5,9),true,(101513/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[87, 16, 86, 55, 23],⟨areaIndex (4,8,9),true,(2393/20000)⟩⟩, .regular ⟨.polynomial 4,[87, 53, 83, 0, 19],⟨areaIndex (4,7,9),true,(56607/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(56607/500000)⟩, ⟨areaIndex (4,8,9),true,(2393/20000)⟩, ⟨areaIndex (0,5,9),true,(101513/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(281811/1000000)⟩, ⟨areaIndex (2,8,9),true,(301883/1000000)⟩, ⟨areaIndex (2,3,4),true,(307433/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(154309/500000)⟩, ⟨areaIndex (0,4,7),true,(154309/500000)⟩, ⟨areaIndex (0,2,4),true,(343407/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(38159/125000)⟩, ⟨areaIndex (2,3,8),false,(301689/500000)⟩, ⟨areaIndex (0,7,8),true,(61309/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[74, 89, 61, 8, 72, 91, 33],⟨areaIndex (2,5,8),true,(133937/1000000)⟩⟩, .regular ⟨.polynomial 29,[9, 78, 70, 10, 8, 83, 51],⟨areaIndex (0,2,7),true,(1991/20000)⟩⟩,
   .regular ⟨.polynomial 30,[93, 24, 4, 65, 90, 63, 30],⟨areaIndex (0,3,8),true,(21647/200000)⟩⟩, .regular ⟨.polynomial 31,[85, 6, 81, 72, 84, 17, 30],⟨areaIndex (1,4,7),true,(105667/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[66, 90, 92, 65, 96, 62, 37],⟨areaIndex (5,8,9),true,(11/80)⟩⟩, .regular ⟨.polynomial 32,[3, 98, 78],⟨areaIndex (0,2,3),true,(5711/20000)⟩⟩,
   .regular ⟨.polynomial 9,[3, 95, 69],⟨areaIndex (0,3,4),true,(58847/200000)⟩⟩, .regular ⟨.polynomial 33,[84, 3, 21],⟨areaIndex (1,3,4),true,(3201/10000)⟩⟩,
   .regular ⟨.polynomial 10,[76, 7, 66],⟨areaIndex (2,4,5),true,(319937/1000000)⟩⟩, .regular ⟨.polynomial 11,[78, 26, 9],⟨areaIndex (2,4,9),true,(322097/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[68, 11, 5],⟨areaIndex (4,5,9),true,(7003/20000)⟩⟩, .regular ⟨.polynomial 13,[4],⟨areaIndex (0,1,3),false,(141153/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(141153/200000)⟩, ⟨areaIndex (4,5,9),true,(7003/20000)⟩, ⟨areaIndex (2,4,9),true,(322097/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(319937/1000000)⟩, ⟨areaIndex (1,3,4),true,(3201/10000)⟩, ⟨areaIndex (0,3,4),true,(58847/200000)⟩,
   ⟨areaIndex (0,2,3),true,(5711/20000)⟩, ⟨areaIndex (5,8,9),true,(11/80)⟩, ⟨areaIndex (1,4,7),true,(105667/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(21647/200000)⟩, ⟨areaIndex (0,2,7),true,(1991/20000)⟩, ⟨areaIndex (2,5,8),true,(133937/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 13,[21],⟨areaIndex (0,3,4),false,(86841/125000)⟩⟩, .regular ⟨.polynomial 14,[5],⟨areaIndex (0,1,4),false,(6799/10000)⟩⟩,
   .regular ⟨.polynomial 15,[5],⟨areaIndex (2,4,9),false,(680063/1000000)⟩⟩, .regular ⟨.polynomial 15,[5],⟨areaIndex (2,4,5),false,(677903/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[5],⟨areaIndex (2,5,9),false,(12997/20000)⟩⟩, .regular ⟨.polynomial 19,[8],⟨areaIndex (2,3,4),false,(680063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[6, 95, 111, 34, 4, 5],⟨areaIndex (0,4,7),false,(601229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[6, 82, 108, 16, 7, 69],⟨areaIndex (1,3,8),false,(14987/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[72, 79, 104, 113, 106, 81, 15],⟨areaIndex (5,7,8),true,(98257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[2, 78, 32, 110, 113, 83, 80],⟨areaIndex (3,8,9),true,(121771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[3, 79, 33, 111, 110, 22],⟨areaIndex (4,8,9),true,(62431/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[74, 0, 29, 112, 74],⟨areaIndex (0,8,9),false,(26491/40000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(26491/40000)⟩, ⟨areaIndex (4,8,9),true,(62431/500000)⟩, ⟨areaIndex (3,8,9),true,(121771/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(98257/1000000)⟩, ⟨areaIndex (1,3,8),false,(14987/20000)⟩, ⟨areaIndex (0,4,7),false,(601229/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(680063/1000000)⟩, ⟨areaIndex (2,5,9),false,(12997/20000)⟩, ⟨areaIndex (2,4,5),false,(677903/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(680063/1000000)⟩, ⟨areaIndex (0,1,4),false,(6799/10000)⟩, ⟨areaIndex (0,3,4),false,(86841/125000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[0, 78, 108, 35, 112, 1],⟨areaIndex (4,7,9),true,(28747/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[5, 85, 101, 102, 105, 96, 29],⟨areaIndex (2,7,9),true,(118923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[36, 86, 93, 99, 129, 35, 39],⟨areaIndex (0,1,7),true,(65297/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[11, 85, 26, 95, 12, 10],⟨areaIndex (2,8,9),false,(291311/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[0, 82, 2, 95, 123, 114, 30],⟨areaIndex (0,5,7),true,(47179/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 83, 3, 96, 34, 92, 91],⟨areaIndex (3,4,7),true,(31807/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[79, 88, 91, 93, 39, 131, 130],⟨areaIndex (0,1,8),true,(128823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[80, 89, 92, 94, 25, 39, 126],⟨areaIndex (0,2,8),true,(32707/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[81, 90, 93, 95, 125, 39, 3],⟨areaIndex (0,7,8),true,(2551/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[82, 91, 94, 96, 15, 60],⟨areaIndex (2,3,8),false,(74959/125000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 127, 111],⟨areaIndex (0,1,3),true,(158297/500000)⟩⟩, .regular ⟨.polynomial 21,[3, 124, 103],⟨areaIndex (0,2,4),true,(69907/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(69907/200000)⟩, ⟨areaIndex (0,1,3),true,(158297/500000)⟩, ⟨areaIndex (2,3,8),false,(74959/125000)⟩,
   ⟨areaIndex (0,7,8),true,(2551/20000)⟩, ⟨areaIndex (0,2,8),true,(32707/200000)⟩, ⟨areaIndex (0,1,8),true,(128823/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(31807/250000)⟩, ⟨areaIndex (0,5,7),true,(47179/500000)⟩, ⟨areaIndex (2,8,9),false,(291311/500000)⟩,
   ⟨areaIndex (0,1,7),true,(65297/500000)⟩, ⟨areaIndex (2,7,9),true,(118923/1000000)⟩, ⟨areaIndex (4,7,9),true,(28747/250000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 22,[125, 3, 93],⟨areaIndex (0,4,7),true,(6271/20000)⟩⟩, .regular ⟨.polynomial 23,[4, 121, 91],⟨areaIndex (0,8,9),true,(6271/20000)⟩⟩,
   .regular ⟨.polynomial 24,[111, 107, 8],⟨areaIndex (2,3,4),true,(78307/250000)⟩⟩, .regular ⟨.polynomial 25,[106, 13, 93],⟨areaIndex (2,8,9),true,(304923/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[98, 97, 19],⟨areaIndex (4,5,7),true,(284257/1000000)⟩⟩, .regular ⟨.polynomial 27,[141, 129, 139, 132, 27],⟨areaIndex (0,5,9),true,(107649/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[131, 17, 130, 99, 23],⟨areaIndex (4,8,9),true,(7821/62500)⟩⟩, .regular ⟨.polynomial 4,[131, 97, 127, 0, 19],⟨areaIndex (4,7,9),true,(115027/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[118, 133, 105, 8, 116, 135, 31],⟨areaIndex (2,5,8),true,(69911/500000)⟩⟩, .regular ⟨.polynomial 29,[9, 122, 114, 10, 8, 127, 95],⟨areaIndex (0,2,7),true,(50939/500000)⟩⟩,
   .regular ⟨.polynomial 30,[137, 24, 4, 109, 134, 107, 74],⟨areaIndex (0,3,8),true,(109101/1000000)⟩⟩, .regular ⟨.polynomial 31,[129, 6, 125, 116, 128, 17, 74],⟨areaIndex (1,4,7),true,(10673/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(10673/100000)⟩, ⟨areaIndex (0,3,8),true,(109101/1000000)⟩, ⟨areaIndex (0,2,7),true,(50939/500000)⟩,
   ⟨areaIndex (2,5,8),true,(69911/500000)⟩, ⟨areaIndex (4,7,9),true,(115027/1000000)⟩, ⟨areaIndex (4,8,9),true,(7821/62500)⟩,
   ⟨areaIndex (0,5,9),true,(107649/1000000)⟩, ⟨areaIndex (4,5,7),true,(284257/1000000)⟩, ⟨areaIndex (2,8,9),true,(304923/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(78307/250000)⟩, ⟨areaIndex (0,8,9),true,(6271/20000)⟩, ⟨areaIndex (0,4,7),true,(6271/20000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 7,[110, 134, 136, 109, 140, 106, 35],⟨areaIndex (5,8,9),true,(1427/10000)⟩⟩, .regular ⟨.polynomial 32,[3, 142, 122],⟨areaIndex (0,2,3),true,(143939/500000)⟩⟩,
   .regular ⟨.polynomial 9,[3, 139, 113],⟨areaIndex (0,3,4),true,(295101/1000000)⟩⟩, .regular ⟨.polynomial 33,[128, 3, 21],⟨areaIndex (1,3,4),true,(163479/500000)⟩⟩,
   .regular ⟨.polynomial 10,[120, 7, 110],⟨areaIndex (2,4,5),true,(162911/500000)⟩⟩, .regular ⟨.polynomial 11,[122, 27, 9],⟨areaIndex (2,4,9),true,(6539/20000)⟩⟩,
   .regular ⟨.polynomial 12,[112, 11, 5],⟨areaIndex (4,5,9),true,(90209/250000)⟩⟩, .regular ⟨.polynomial 13,[4],⟨areaIndex (0,1,3),false,(704899/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[21],⟨areaIndex (0,3,4),false,(341703/500000)⟩⟩, .regular ⟨.polynomial 14,[5],⟨areaIndex (0,1,4),false,(336521/500000)⟩⟩,
   .regular ⟨.polynomial 15,[5],⟨areaIndex (2,4,9),false,(337089/500000)⟩⟩, .regular ⟨.polynomial 15,[5],⟨areaIndex (2,4,5),false,(13461/20000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(13461/20000)⟩, ⟨areaIndex (2,4,9),false,(337089/500000)⟩, ⟨areaIndex (0,1,4),false,(336521/500000)⟩,
   ⟨areaIndex (0,3,4),false,(341703/500000)⟩, ⟨areaIndex (0,1,3),false,(704899/1000000)⟩, ⟨areaIndex (4,5,9),true,(90209/250000)⟩,
   ⟨areaIndex (2,4,9),true,(6539/20000)⟩, ⟨areaIndex (2,4,5),true,(162911/500000)⟩, ⟨areaIndex (1,3,4),true,(163479/500000)⟩,
   ⟨areaIndex (0,3,4),true,(295101/1000000)⟩, ⟨areaIndex (0,2,3),true,(143939/500000)⟩, ⟨areaIndex (5,8,9),true,(1427/10000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 16,[5],⟨areaIndex (2,5,9),false,(159791/250000)⟩⟩, .support 34 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [24, 3] ⟨areaIndex (1,4,7),true,(53631/500000)⟩,
   .regular ⟨.polynomial 19,[9],⟨areaIndex (2,3,4),false,(337089/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[7, 140, 156, 36, 5, 6],⟨areaIndex (0,4,7),false,(947/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[7, 127, 153, 17, 8, 114],⟨areaIndex (1,3,8),false,(746831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[1, 122, 32, 154, 157, 127, 124],⟨areaIndex (3,8,9),true,(4889/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[2, 123, 33, 155, 154, 22],⟨areaIndex (4,8,9),true,(1589/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[118, 0, 29, 156, 118],⟨areaIndex (0,8,9),false,(660017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[0, 122, 152, 35, 156, 1],⟨areaIndex (4,7,9),true,(1157/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 129, 145, 146, 149, 140, 29],⟨areaIndex (2,7,9),true,(119389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[36, 130, 137, 143, 173, 35, 39],⟨areaIndex (0,1,7),true,(133231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[11, 129, 26, 139, 12, 10],⟨areaIndex (2,8,9),false,(115237/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(115237/200000)⟩, ⟨areaIndex (0,1,7),true,(133231/1000000)⟩, ⟨areaIndex (2,7,9),true,(119389/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(1157/10000)⟩, ⟨areaIndex (0,8,9),false,(660017/1000000)⟩, ⟨areaIndex (4,8,9),true,(1589/12500)⟩,
   ⟨areaIndex (3,8,9),true,(4889/40000)⟩, ⟨areaIndex (1,3,8),false,(746831/1000000)⟩, ⟨areaIndex (0,4,7),false,(947/1600)⟩,
   ⟨areaIndex (2,3,4),false,(337089/500000)⟩, ⟨areaIndex (1,4,7),true,(53631/500000)⟩, ⟨areaIndex (2,5,9),false,(159791/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[0, 126, 2, 139, 167, 158, 30],⟨areaIndex (0,5,7),true,(23841/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 127, 3, 140, 34, 136, 135],⟨areaIndex (3,4,7),true,(64273/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[123, 132, 135, 137, 39, 175, 174],⟨areaIndex (0,1,8),true,(209/1600)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[124, 133, 136, 138, 25, 39, 170],⟨areaIndex (0,2,8),true,(164881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[125, 134, 137, 139, 169, 39, 3],⟨areaIndex (0,7,8),true,(8031/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[126, 135, 138, 140, 14, 104],⟨areaIndex (2,3,8),false,(119747/200000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 171, 155],⟨areaIndex (0,1,3),true,(319231/1000000)⟩⟩, .regular ⟨.polynomial 21,[3, 168, 147],⟨areaIndex (0,2,4),true,(350881/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[169, 3, 137],⟨areaIndex (0,4,7),true,(4914/15625)⟩⟩, .regular ⟨.polynomial 23,[4, 165, 135],⟨areaIndex (0,8,9),true,(4914/15625)⟩⟩,
   .regular ⟨.polynomial 35,[159, 20, 8],⟨areaIndex (1,3,4),true,(41101/125000)⟩⟩, .regular ⟨.polynomial 24,[156, 152, 9],⟨areaIndex (2,3,4),true,(157273/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(157273/500000)⟩, ⟨areaIndex (1,3,4),true,(41101/125000)⟩, ⟨areaIndex (0,8,9),true,(4914/15625)⟩,
   ⟨areaIndex (0,4,7),true,(4914/15625)⟩, ⟨areaIndex (0,2,4),true,(350881/1000000)⟩, ⟨areaIndex (0,1,3),true,(319231/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(119747/200000)⟩, ⟨areaIndex (0,7,8),true,(8031/62500)⟩, ⟨areaIndex (0,2,8),true,(164881/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(209/1600)⟩, ⟨areaIndex (3,4,7),true,(64273/500000)⟩, ⟨areaIndex (0,5,7),true,(23841/250000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 25,[151, 14, 138],⟨areaIndex (2,8,9),true,(305389/1000000)⟩⟩, .regular ⟨.polynomial 27,[185, 173, 183, 176, 27],⟨areaIndex (0,5,9),true,(54373/500000)⟩⟩,
   .regular ⟨.polynomial 2,[175, 17, 174, 143, 22],⟨areaIndex (4,8,9),true,(63613/500000)⟩⟩, .regular ⟨.polynomial 4,[175, 141, 171, 0, 19],⟨areaIndex (4,7,9),true,(23143/200000)⟩⟩,
   .regular ⟨.polynomial 28,[162, 177, 149, 8, 160, 179, 31],⟨areaIndex (2,5,8),true,(142321/1000000)⟩⟩, .regular ⟨.polynomial 29,[9, 166, 158, 10, 8, 171, 139],⟨areaIndex (0,2,7),true,(10239/100000)⟩⟩,
   .regular ⟨.polynomial 30,[181, 24, 4, 153, 178, 151, 118],⟨areaIndex (0,3,8),true,(21857/200000)⟩⟩, .regular ⟨.polynomial 7,[153, 177, 179, 152, 183, 149, 34],⟨areaIndex (5,8,9),true,(18133/125000)⟩⟩,
   .regular ⟨.polynomial 32,[2, 185, 165],⟨areaIndex (0,2,3),true,(28839/100000)⟩⟩, .regular ⟨.polynomial 9,[2, 182, 156],⟨areaIndex (0,3,4),true,(59057/200000)⟩⟩,
   .regular ⟨.polynomial 10,[162, 5, 152],⟨areaIndex (2,4,5),true,(328321/1000000)⟩⟩, .regular ⟨.polynomial 11,[164, 25, 7],⟨areaIndex (2,4,9),true,(41013/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(41013/125000)⟩, ⟨areaIndex (2,4,5),true,(328321/1000000)⟩, ⟨areaIndex (0,3,4),true,(59057/200000)⟩,
   ⟨areaIndex (0,2,3),true,(28839/100000)⟩, ⟨areaIndex (5,8,9),true,(18133/125000)⟩, ⟨areaIndex (0,3,8),true,(21857/200000)⟩,
   ⟨areaIndex (0,2,7),true,(10239/100000)⟩, ⟨areaIndex (2,5,8),true,(142321/1000000)⟩, ⟨areaIndex (4,7,9),true,(23143/200000)⟩,
   ⟨areaIndex (4,8,9),true,(63613/500000)⟩, ⟨areaIndex (0,5,9),true,(54373/500000)⟩, ⟨areaIndex (2,8,9),true,(305389/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 12,[154, 9, 4],⟨areaIndex (4,5,9),true,(36529/100000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,3),false,(140943/200000)⟩⟩,
   .regular ⟨.polynomial 13,[19],⟨areaIndex (0,3,4),false,(680769/1000000)⟩⟩, .regular ⟨.polynomial 14,[16],⟨areaIndex (0,1,4),false,(83899/125000)⟩⟩,
   .regular ⟨.polynomial 15,[5],⟨areaIndex (2,4,9),false,(671679/1000000)⟩⟩, .regular ⟨.polynomial 15,[5],⟨areaIndex (2,4,5),false,(83987/125000)⟩⟩,
   .regular ⟨.polynomial 16,[5],⟨areaIndex (2,5,9),false,(63471/100000)⟩⟩, .support 34 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [22, 3] ⟨areaIndex (1,4,7),true,(54077/500000)⟩,
   .regular ⟨.polynomial 19,[9],⟨areaIndex (2,3,4),false,(671679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[7, 182, 198, 34, 5, 6],⟨areaIndex (0,4,7),false,(294833/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[7, 169, 195, 15, 8, 156],⟨areaIndex (1,3,8),false,(373117/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[1, 164, 30, 196, 199, 169, 166],⟨areaIndex (3,8,9),true,(24467/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(24467/200000)⟩, ⟨areaIndex (1,3,8),false,(373117/500000)⟩, ⟨areaIndex (0,4,7),false,(294833/500000)⟩,
   ⟨areaIndex (2,3,4),false,(671679/1000000)⟩, ⟨areaIndex (1,4,7),true,(54077/500000)⟩, ⟨areaIndex (2,5,9),false,(63471/100000)⟩,
   ⟨areaIndex (2,4,5),false,(83987/125000)⟩, ⟨areaIndex (2,4,9),false,(671679/1000000)⟩, ⟨areaIndex (0,1,4),false,(83899/125000)⟩,
   ⟨areaIndex (0,3,4),false,(680769/1000000)⟩, ⟨areaIndex (0,1,3),false,(140943/200000)⟩, ⟨areaIndex (4,5,9),true,(36529/100000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[2, 165, 31, 197, 196, 20],⟨areaIndex (4,8,9),true,(25541/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[160, 0, 27, 198, 160],⟨areaIndex (0,8,9),false,(82429/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[0, 164, 194, 33, 198, 1],⟨areaIndex (4,7,9),true,(23177/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 171, 187, 188, 191, 182, 26],⟨areaIndex (2,7,9),true,(119469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[34, 172, 179, 185, 215, 33, 37],⟨areaIndex (0,1,7),true,(4187/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[11, 171, 24, 181, 12, 10],⟨areaIndex (2,8,9),false,(71699/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[0, 168, 2, 181, 209, 200, 28],⟨areaIndex (0,5,7),true,(1493/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 169, 3, 182, 31, 178, 177],⟨areaIndex (3,4,7),true,(3223/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[165, 174, 177, 179, 37, 217, 216],⟨areaIndex (0,1,8),true,(26209/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[166, 175, 178, 180, 24, 37, 212],⟨areaIndex (0,2,8),true,(165177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[167, 176, 179, 181, 211, 37, 3],⟨areaIndex (0,7,8),true,(32169/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[168, 177, 180, 182, 14, 146],⟨areaIndex (2,3,8),false,(598337/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(598337/1000000)⟩, ⟨areaIndex (0,7,8),true,(32169/250000)⟩, ⟨areaIndex (0,2,8),true,(165177/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(26209/200000)⟩, ⟨areaIndex (3,4,7),true,(3223/25000)⟩, ⟨areaIndex (0,5,7),true,(1493/15625)⟩,
   ⟨areaIndex (2,8,9),false,(71699/125000)⟩, ⟨areaIndex (0,1,7),true,(4187/31250)⟩, ⟨areaIndex (2,7,9),true,(119469/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(23177/200000)⟩, ⟨areaIndex (0,8,9),false,(82429/125000)⟩, ⟨areaIndex (4,8,9),true,(25541/200000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 20,[7, 213, 197],⟨areaIndex (0,1,3),true,(19999/62500)⟩⟩, .regular ⟨.polynomial 21,[3, 210, 189],⟨areaIndex (0,2,4),true,(351177/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[211, 3, 179],⟨areaIndex (0,4,7),true,(78669/250000)⟩⟩, .regular ⟨.polynomial 23,[4, 207, 177],⟨areaIndex (0,8,9),true,(78669/250000)⟩⟩,
   .regular ⟨.polynomial 35,[201, 20, 8],⟨areaIndex (1,3,4),true,(165037/500000)⟩⟩, .regular ⟨.polynomial 24,[198, 194, 9],⟨areaIndex (2,3,4),true,(7873/25000)⟩⟩,
   .regular ⟨.polynomial 25,[193, 14, 180],⟨areaIndex (2,8,9),true,(305469/1000000)⟩⟩, .regular ⟨.polynomial 27,[227, 215, 225, 218, 27],⟨areaIndex (0,5,9),true,(54523/500000)⟩⟩,
   .regular ⟨.polynomial 2,[217, 17, 216, 185, 22],⟨areaIndex (4,8,9),true,(31933/250000)⟩⟩, .regular ⟨.polynomial 4,[217, 183, 213, 0, 19],⟨areaIndex (4,7,9),true,(115889/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[204, 219, 191, 8, 202, 221, 31],⟨areaIndex (2,5,8),true,(142913/1000000)⟩⟩, .regular ⟨.polynomial 29,[9, 208, 200, 10, 8, 213, 181],⟨areaIndex (0,2,7),true,(51259/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(51259/500000)⟩, ⟨areaIndex (2,5,8),true,(142913/1000000)⟩, ⟨areaIndex (4,7,9),true,(115889/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(31933/250000)⟩, ⟨areaIndex (0,5,9),true,(54523/500000)⟩, ⟨areaIndex (2,8,9),true,(305469/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(7873/25000)⟩, ⟨areaIndex (1,3,4),true,(165037/500000)⟩, ⟨areaIndex (0,8,9),true,(78669/250000)⟩,
   ⟨areaIndex (0,4,7),true,(78669/250000)⟩, ⟨areaIndex (0,2,4),true,(351177/1000000)⟩, ⟨areaIndex (0,1,3),true,(19999/62500)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 30,[223, 24, 4, 195, 220, 193, 160],⟨areaIndex (0,3,8),true,(109333/1000000)⟩⟩, .regular ⟨.polynomial 7,[195, 219, 221, 194, 225, 191, 34],⟨areaIndex (5,8,9),true,(72813/500000)⟩⟩,
   .regular ⟨.polynomial 32,[2, 227, 207],⟨areaIndex (0,2,3),true,(144259/500000)⟩⟩, .regular ⟨.polynomial 9,[2, 224, 198],⟨areaIndex (0,3,4),true,(295333/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[204, 5, 194],⟨areaIndex (2,4,5),true,(328913/1000000)⟩⟩, .regular ⟨.polynomial 11,[206, 25, 7],⟨areaIndex (2,4,9),true,(164179/500000)⟩⟩,
   .regular ⟨.polynomial 12,[196, 9, 4],⟨areaIndex (4,5,9),true,(183179/500000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,3),false,(704667/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[19],⟨areaIndex (0,3,4),false,(42501/62500)⟩⟩, .regular ⟨.polynomial 14,[16],⟨areaIndex (0,1,4),false,(334963/500000)⟩⟩,
   .regular ⟨.polynomial 15,[5],⟨areaIndex (2,4,9),false,(671087/1000000)⟩⟩, .regular ⟨.polynomial 15,[5],⟨areaIndex (2,4,5),false,(335821/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(335821/500000)⟩, ⟨areaIndex (2,4,9),false,(671087/1000000)⟩, ⟨areaIndex (0,1,4),false,(334963/500000)⟩,
   ⟨areaIndex (0,3,4),false,(42501/62500)⟩, ⟨areaIndex (0,1,3),false,(704667/1000000)⟩, ⟨areaIndex (4,5,9),true,(183179/500000)⟩,
   ⟨areaIndex (2,4,9),true,(164179/500000)⟩, ⟨areaIndex (2,4,5),true,(328913/1000000)⟩, ⟨areaIndex (0,3,4),true,(295333/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(144259/500000)⟩, ⟨areaIndex (5,8,9),true,(72813/500000)⟩, ⟨areaIndex (0,3,8),true,(109333/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 16,[5],⟨areaIndex (2,5,9),false,(316821/500000)⟩⟩, .support 34 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [22, 3] ⟨areaIndex (1,4,7),true,(21721/200000)⟩,
   .regular ⟨.polynomial 19,[9],⟨areaIndex (2,3,4),false,(671087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[7, 224, 240, 34, 5, 6],⟨areaIndex (0,4,7),false,(294469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[7, 211, 237, 15, 8, 198],⟨areaIndex (1,3,8),false,(46629/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[1, 206, 30, 238, 241, 211, 208],⟨areaIndex (3,8,9),true,(122371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[2, 207, 31, 239, 238, 20],⟨areaIndex (4,8,9),true,(12789/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[202, 0, 27, 240, 202],⟨areaIndex (0,8,9),false,(659247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[0, 206, 236, 33, 240, 1],⟨areaIndex (4,7,9),true,(14493/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 213, 229, 230, 233, 224, 26],⟨areaIndex (2,7,9),true,(23897/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[34, 214, 221, 227, 257, 33, 37],⟨areaIndex (0,1,7),true,(134193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[11, 213, 24, 223, 12, 10],⟨areaIndex (2,8,9),false,(572979/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(572979/1000000)⟩, ⟨areaIndex (0,1,7),true,(134193/1000000)⟩, ⟨areaIndex (2,7,9),true,(23897/200000)⟩,
   ⟨areaIndex (4,7,9),true,(14493/125000)⟩, ⟨areaIndex (0,8,9),false,(659247/1000000)⟩, ⟨areaIndex (4,8,9),true,(12789/100000)⟩,
   ⟨areaIndex (3,8,9),true,(122371/1000000)⟩, ⟨areaIndex (1,3,8),false,(46629/62500)⟩, ⟨areaIndex (0,4,7),false,(294469/500000)⟩,
   ⟨areaIndex (2,3,4),false,(671087/1000000)⟩, ⟨areaIndex (1,4,7),true,(21721/200000)⟩, ⟨areaIndex (2,5,9),false,(316821/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[0, 210, 2, 223, 251, 242, 28],⟨areaIndex (0,5,7),true,(23901/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 211, 3, 224, 31, 220, 219],⟨areaIndex (3,4,7),true,(129019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[207, 216, 219, 221, 37, 259, 258],⟨areaIndex (0,1,8),true,(26233/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[208, 217, 220, 222, 24, 37, 254],⟨areaIndex (0,2,8),true,(33049/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[209, 218, 221, 223, 253, 37, 3],⟨areaIndex (0,7,8),true,(128713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[210, 219, 222, 224, 14, 188],⟨areaIndex (2,3,8),false,(598243/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 255, 239],⟨areaIndex (0,1,3),true,(320193/1000000)⟩⟩, .regular ⟨.polynomial 21,[3, 252, 231],⟨areaIndex (0,2,4),true,(70249/200000)⟩⟩,
   .regular ⟨.polynomial 22,[253, 3, 221],⟨areaIndex (0,4,7),true,(314713/1000000)⟩⟩, .regular ⟨.polynomial 23,[4, 249, 219],⟨areaIndex (0,8,9),true,(314713/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[243, 20, 8],⟨areaIndex (1,3,4),true,(5166/15625)⟩⟩, .regular ⟨.polynomial 24,[240, 236, 9],⟨areaIndex (2,3,4),true,(315019/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(315019/1000000)⟩, ⟨areaIndex (1,3,4),true,(5166/15625)⟩, ⟨areaIndex (0,8,9),true,(314713/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(314713/1000000)⟩, ⟨areaIndex (0,2,4),true,(70249/200000)⟩, ⟨areaIndex (0,1,3),true,(320193/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(598243/1000000)⟩, ⟨areaIndex (0,7,8),true,(128713/1000000)⟩, ⟨areaIndex (0,2,8),true,(33049/200000)⟩,
   ⟨areaIndex (0,1,8),true,(26233/200000)⟩, ⟨areaIndex (3,4,7),true,(129019/1000000)⟩, ⟨areaIndex (0,5,7),true,(23901/250000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 25,[235, 14, 222],⟨areaIndex (2,8,9),true,(61097/200000)⟩⟩, .regular ⟨.polynomial 27,[269, 257, 267, 260, 27],⟨areaIndex (0,5,9),true,(27313/250000)⟩⟩,
   .regular ⟨.polynomial 2,[259, 17, 258, 227, 22],⟨areaIndex (4,8,9),true,(127899/1000000)⟩⟩, .regular ⟨.polynomial 4,[259, 225, 255, 0, 19],⟨areaIndex (4,7,9),true,(23189/200000)⟩⟩,
   .regular ⟨.polynomial 28,[246, 261, 233, 8, 244, 263, 31],⟨areaIndex (2,5,8),true,(143081/1000000)⟩⟩, .regular ⟨.polynomial 29,[9, 250, 242, 10, 8, 255, 223],⟨areaIndex (0,2,7),true,(102551/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[265, 24, 4, 237, 262, 235, 202],⟨areaIndex (0,3,8),true,(54681/500000)⟩⟩, .regular ⟨.polynomial 7,[237, 261, 263, 236, 267, 233, 34],⟨areaIndex (5,8,9),true,(145787/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[2, 269, 249],⟨areaIndex (0,2,3),true,(288551/1000000)⟩⟩, .regular ⟨.polynomial 9,[2, 266, 240],⟨areaIndex (0,3,4),true,(147681/500000)⟩⟩,
   .regular ⟨.polynomial 10,[246, 5, 236],⟨areaIndex (2,4,5),true,(329081/1000000)⟩⟩, .regular ⟨.polynomial 11,[248, 25, 7],⟨areaIndex (2,4,9),true,(32843/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(32843/100000)⟩, ⟨areaIndex (2,4,5),true,(329081/1000000)⟩, ⟨areaIndex (0,3,4),true,(147681/500000)⟩,
   ⟨areaIndex (0,2,3),true,(288551/1000000)⟩, ⟨areaIndex (5,8,9),true,(145787/1000000)⟩, ⟨areaIndex (0,3,8),true,(54681/500000)⟩,
   ⟨areaIndex (0,2,7),true,(102551/1000000)⟩, ⟨areaIndex (2,5,8),true,(143081/1000000)⟩, ⟨areaIndex (4,7,9),true,(23189/200000)⟩,
   ⟨areaIndex (4,8,9),true,(127899/1000000)⟩, ⟨areaIndex (0,5,9),true,(27313/250000)⟩, ⟨areaIndex (2,8,9),true,(61097/200000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 12,[238, 9, 4],⟨areaIndex (4,5,9),true,(183343/500000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,3),false,(352319/500000)⟩⟩,
   .regular ⟨.polynomial 13,[19],⟨areaIndex (0,3,4),false,(679807/1000000)⟩⟩, .regular ⟨.polynomial 14,[16],⟨areaIndex (0,1,4),false,(10459/15625)⟩⟩,
   .regular ⟨.polynomial 15,[5],⟨areaIndex (2,4,9),false,(670919/1000000)⟩⟩, .regular ⟨.polynomial 15,[5],⟨areaIndex (2,4,5),false,(67157/100000)⟩⟩,
   .regular ⟨.polynomial 16,[5],⟨areaIndex (2,5,9),false,(316657/500000)⟩⟩, .support 34 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [22, 3] ⟨areaIndex (1,4,7),true,(108787/1000000)⟩,
   .regular ⟨.polynomial 19,[9],⟨areaIndex (2,3,4),false,(670919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[7, 266, 282, 34, 5, 6],⟨areaIndex (0,4,7),false,(147177/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[7, 253, 279, 15, 8, 240],⟨areaIndex (1,3,8),false,(373007/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[1, 248, 30, 280, 283, 253, 250],⟨areaIndex (3,8,9),true,(61191/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(61191/500000)⟩, ⟨areaIndex (1,3,8),false,(373007/500000)⟩, ⟨areaIndex (0,4,7),false,(147177/250000)⟩,
   ⟨areaIndex (2,3,4),false,(670919/1000000)⟩, ⟨areaIndex (1,4,7),true,(108787/1000000)⟩, ⟨areaIndex (2,5,9),false,(316657/500000)⟩,
   ⟨areaIndex (2,4,5),false,(67157/100000)⟩, ⟨areaIndex (2,4,9),false,(670919/1000000)⟩, ⟨areaIndex (0,1,4),false,(10459/15625)⟩,
   ⟨areaIndex (0,3,4),false,(679807/1000000)⟩, ⟨areaIndex (0,1,3),false,(352319/500000)⟩, ⟨areaIndex (4,5,9),true,(183343/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[2, 249, 31, 281, 280, 20],⟨areaIndex (4,8,9),true,(127949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[244, 0, 27, 282, 244],⟨areaIndex (0,8,9),false,(164797/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[0, 248, 278, 33, 282, 1],⟨areaIndex (4,7,9),true,(57981/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 255, 271, 272, 275, 266, 26],⟨areaIndex (2,7,9),true,(1867/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[34, 256, 263, 269, 299, 33, 37],⟨areaIndex (0,1,7),true,(134251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[11, 255, 24, 265, 12, 10],⟨areaIndex (2,8,9),false,(286401/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[0, 252, 2, 265, 293, 284, 28],⟨areaIndex (0,5,7),true,(47819/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 253, 3, 266, 31, 262, 261],⟨areaIndex (3,4,7),true,(64523/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[249, 258, 261, 263, 37, 301, 300],⟨areaIndex (0,1,8),true,(131199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[250, 259, 262, 264, 24, 37, 296],⟨areaIndex (0,2,8),true,(165261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[251, 260, 263, 265, 295, 37, 3],⟨areaIndex (0,7,8),true,(32181/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[252, 261, 264, 266, 14, 230],⟨areaIndex (2,3,8),false,(74777/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(74777/125000)⟩, ⟨areaIndex (0,7,8),true,(32181/250000)⟩, ⟨areaIndex (0,2,8),true,(165261/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(131199/1000000)⟩, ⟨areaIndex (3,4,7),true,(64523/500000)⟩, ⟨areaIndex (0,5,7),true,(47819/500000)⟩,
   ⟨areaIndex (2,8,9),false,(286401/500000)⟩, ⟨areaIndex (0,1,7),true,(134251/1000000)⟩, ⟨areaIndex (2,7,9),true,(1867/15625)⟩,
   ⟨areaIndex (4,7,9),true,(57981/500000)⟩, ⟨areaIndex (0,8,9),false,(164797/250000)⟩, ⟨areaIndex (4,8,9),true,(127949/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 20,[7, 297, 281],⟨areaIndex (0,1,3),true,(320251/1000000)⟩⟩, .regular ⟨.polynomial 21,[3, 294, 273],⟨areaIndex (0,2,4),true,(351261/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[295, 3, 263],⟨areaIndex (0,4,7),true,(78681/250000)⟩⟩, .regular ⟨.polynomial 23,[4, 291, 261],⟨areaIndex (0,8,9),true,(78681/250000)⟩⟩,
   .regular ⟨.polynomial 35,[285, 20, 8],⟨areaIndex (1,3,4),true,(330833/1000000)⟩⟩, .regular ⟨.polynomial 24,[282, 278, 9],⟨areaIndex (2,3,4),true,(157523/500000)⟩⟩,
   .regular ⟨.polynomial 25,[277, 14, 264],⟨areaIndex (2,8,9),true,(19093/62500)⟩⟩, .regular ⟨.polynomial 27,[311, 299, 309, 302, 27],⟨areaIndex (0,5,9),true,(54671/500000)⟩⟩,
   .regular ⟨.polynomial 2,[301, 17, 300, 269, 22],⟨areaIndex (4,8,9),true,(7997/62500)⟩⟩, .regular ⟨.polynomial 4,[301, 267, 297, 0, 19],⟨areaIndex (4,7,9),true,(115963/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[288, 303, 275, 8, 286, 305, 31],⟨areaIndex (2,5,8),true,(143127/1000000)⟩⟩, .regular ⟨.polynomial 29,[9, 292, 284, 10, 8, 297, 265],⟨areaIndex (0,2,7),true,(641/6250)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(641/6250)⟩, ⟨areaIndex (2,5,8),true,(143127/1000000)⟩, ⟨areaIndex (4,7,9),true,(115963/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(7997/62500)⟩, ⟨areaIndex (0,5,9),true,(54671/500000)⟩, ⟨areaIndex (2,8,9),true,(19093/62500)⟩,
   ⟨areaIndex (2,3,4),true,(157523/500000)⟩, ⟨areaIndex (1,3,4),true,(330833/1000000)⟩, ⟨areaIndex (0,8,9),true,(78681/250000)⟩,
   ⟨areaIndex (0,4,7),true,(78681/250000)⟩, ⟨areaIndex (0,2,4),true,(351261/1000000)⟩, ⟨areaIndex (0,1,3),true,(320251/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 30,[307, 24, 4, 279, 304, 277, 244],⟨areaIndex (0,3,8),true,(54687/500000)⟩⟩, .regular ⟨.polynomial 7,[279, 303, 305, 278, 309, 275, 34],⟨areaIndex (5,8,9),true,(18229/125000)⟩⟩,
   .regular ⟨.polynomial 32,[2, 311, 291],⟨areaIndex (0,2,3),true,(3607/12500)⟩⟩, .regular ⟨.polynomial 9,[2, 308, 282],⟨areaIndex (0,3,4),true,(147687/500000)⟩⟩,
   .regular ⟨.polynomial 10,[288, 5, 278],⟨areaIndex (2,4,5),true,(329127/1000000)⟩⟩, .regular ⟨.polynomial 11,[290, 25, 7],⟨areaIndex (2,4,9),true,(328451/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[280, 9, 4],⟨areaIndex (4,5,9),true,(5731/15625)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,3),false,(352313/500000)⟩⟩,
   .regular ⟨.polynomial 13,[19],⟨areaIndex (0,3,4),false,(679749/1000000)⟩⟩, .regular ⟨.polynomial 14,[16],⟨areaIndex (0,1,4),false,(669167/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[5],⟨areaIndex (2,4,9),false,(670873/1000000)⟩⟩, .regular ⟨.polynomial 15,[5],⟨areaIndex (2,4,5),false,(671549/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(671549/1000000)⟩, ⟨areaIndex (2,4,9),false,(670873/1000000)⟩, ⟨areaIndex (0,1,4),false,(669167/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(679749/1000000)⟩, ⟨areaIndex (0,1,3),false,(352313/500000)⟩, ⟨areaIndex (4,5,9),true,(5731/15625)⟩,
   ⟨areaIndex (2,4,9),true,(328451/1000000)⟩, ⟨areaIndex (2,4,5),true,(329127/1000000)⟩, ⟨areaIndex (0,3,4),true,(147687/500000)⟩,
   ⟨areaIndex (0,2,3),true,(3607/12500)⟩, ⟨areaIndex (5,8,9),true,(18229/125000)⟩, ⟨areaIndex (0,3,8),true,(54687/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 16,[5],⟨areaIndex (2,5,9),false,(9894/15625)⟩⟩, .support 34 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [22, 3] ⟨areaIndex (1,4,7),true,(13607/125000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[6, 307, 323, 33, 4, 5],⟨areaIndex (0,4,7),false,(147159/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[6, 294, 320, 14, 7, 281],⟨areaIndex (1,3,8),false,(373/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[1, 289, 29, 321, 324, 294, 291],⟨areaIndex (3,8,9),true,(61193/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[2, 290, 30, 322, 321, 19],⟨areaIndex (4,8,9),true,(127967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[285, 0, 26, 323, 285],⟨areaIndex (0,8,9),false,(65917/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[0, 289, 319, 32, 323, 1],⟨areaIndex (4,7,9),true,(1812/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 296, 312, 313, 316, 307, 25],⟨areaIndex (2,7,9),true,(119489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[33, 297, 304, 310, 340, 32, 36],⟨areaIndex (0,1,7),true,(134267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[10, 296, 23, 306, 11, 9],⟨areaIndex (2,8,9),false,(35797/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[0, 293, 2, 306, 334, 325, 27],⟨areaIndex (0,5,7),true,(95653/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(95653/1000000)⟩, ⟨areaIndex (2,8,9),false,(35797/62500)⟩, ⟨areaIndex (0,1,7),true,(134267/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(119489/1000000)⟩, ⟨areaIndex (4,7,9),true,(1812/15625)⟩, ⟨areaIndex (0,8,9),false,(65917/100000)⟩,
   ⟨areaIndex (4,8,9),true,(127967/1000000)⟩, ⟨areaIndex (3,8,9),true,(61193/500000)⟩, ⟨areaIndex (1,3,8),false,(373/500)⟩,
   ⟨areaIndex (0,4,7),false,(147159/250000)⟩, ⟨areaIndex (1,4,7),true,(13607/125000)⟩, ⟨areaIndex (2,5,9),false,(9894/15625)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 294, 3, 307, 30, 303, 302],⟨areaIndex (3,4,7),true,(64527/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[290, 299, 302, 304, 22, 35, 336],⟨areaIndex (0,2,8),true,(33053/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[291, 300, 303, 305, 335, 35, 2],⟨areaIndex (0,7,8),true,(128729/1000000)⟩⟩, .regular ⟨.polynomial 20,[5, 336, 320],⟨areaIndex (0,1,3),true,(320267/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 333, 312],⟨areaIndex (0,2,4),true,(70253/200000)⟩⟩, .regular ⟨.polynomial 22,[334, 2, 302],⟨areaIndex (0,4,7),true,(314729/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 330, 300],⟨areaIndex (0,8,9),true,(314729/1000000)⟩⟩, .regular ⟨.polynomial 35,[324, 17, 6],⟨areaIndex (1,3,4),true,(33091/100000)⟩⟩,
   .regular ⟨.polynomial 36,[317, 11, 12],⟨areaIndex (2,4,9),true,(328457/1000000)⟩⟩, .regular ⟨.polynomial 25,[316, 12, 303],⟨areaIndex (2,8,9),true,(305489/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[350, 338, 348, 341, 24],⟨areaIndex (0,5,9),true,(1709/15625)⟩⟩, .regular ⟨.polynomial 2,[340, 15, 339, 308, 20],⟨areaIndex (4,8,9),true,(3999/31250)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(3999/31250)⟩, ⟨areaIndex (0,5,9),true,(1709/15625)⟩, ⟨areaIndex (2,8,9),true,(305489/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(328457/1000000)⟩, ⟨areaIndex (1,3,4),true,(33091/100000)⟩, ⟨areaIndex (0,8,9),true,(314729/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(314729/1000000)⟩, ⟨areaIndex (0,2,4),true,(70253/200000)⟩, ⟨areaIndex (0,1,3),true,(320267/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(128729/1000000)⟩, ⟨areaIndex (0,2,8),true,(33053/200000)⟩, ⟨areaIndex (3,4,7),true,(64527/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 28,[326, 341, 313, 7, 324, 343, 27],⟨areaIndex (2,5,8),true,(7157/50000)⟩⟩, .regular ⟨.polynomial 29,[8, 330, 322, 9, 7, 335, 303],⟨areaIndex (0,2,7),true,(51281/500000)⟩⟩,
   .regular ⟨.polynomial 30,[345, 21, 3, 317, 342, 315, 282],⟨areaIndex (0,3,8),true,(54689/500000)⟩⟩, .regular ⟨.polynomial 7,[317, 341, 343, 316, 347, 313, 30],⟨areaIndex (5,8,9),true,(29169/200000)⟩⟩,
   .regular ⟨.polynomial 32,[2, 349, 329],⟨areaIndex (0,2,3),true,(144281/500000)⟩⟩, .regular ⟨.polynomial 9,[2, 346, 320],⟨areaIndex (0,3,4),true,(147689/500000)⟩⟩,
   .regular ⟨.polynomial 10,[326, 5, 316],⟨areaIndex (2,4,5),true,(16457/50000)⟩⟩, .regular ⟨.polynomial 12,[317, 7, 3],⟨areaIndex (4,5,9),true,(366813/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[2],⟨areaIndex (0,1,3),false,(352311/500000)⟩⟩, .regular ⟨.polynomial 13,[17],⟨areaIndex (0,3,4),false,(679733/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[14],⟨areaIndex (0,1,4),false,(66909/100000)⟩⟩, .regular ⟨.polynomial 15,[4],⟨areaIndex (2,4,9),false,(33543/50000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(33543/50000)⟩, ⟨areaIndex (0,1,4),false,(66909/100000)⟩, ⟨areaIndex (0,3,4),false,(679733/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(352311/500000)⟩, ⟨areaIndex (4,5,9),true,(366813/1000000)⟩, ⟨areaIndex (2,4,5),true,(16457/50000)⟩,
   ⟨areaIndex (0,3,4),true,(147689/500000)⟩, ⟨areaIndex (0,2,3),true,(144281/500000)⟩, ⟨areaIndex (5,8,9),true,(29169/200000)⟩,
   ⟨areaIndex (0,3,8),true,(54689/500000)⟩, ⟨areaIndex (0,2,7),true,(51281/500000)⟩, ⟨areaIndex (2,5,8),true,(7157/50000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 15,[15],⟨areaIndex (2,4,5),false,(671543/1000000)⟩⟩, .regular ⟨.polynomial 16,[5],⟨areaIndex (2,5,9),false,(633187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[5, 343, 359, 28, 3, 4],⟨areaIndex (0,4,7),false,(294307/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[5, 330, 356, 12, 6, 317],⟨areaIndex (1,3,8),false,(186499/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[1, 325, 25, 357, 356, 32],⟨areaIndex (4,8,9),true,(127973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[320, 0, 22, 358, 320],⟨areaIndex (0,8,9),false,(164791/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[0, 324, 354, 27, 358, 1],⟨areaIndex (4,7,9),true,(11597/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[3, 331, 347, 348, 351, 342, 21],⟨areaIndex (2,7,9),true,(11949/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[7, 330, 19, 340, 8, 6],⟨areaIndex (2,8,9),false,(286369/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[0, 327, 1, 340, 368, 359, 22],⟨areaIndex (0,5,7),true,(95659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[323, 332, 335, 337, 17, 29, 369],⟨areaIndex (0,2,8),true,(82633/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[324, 333, 336, 338, 368, 29, 1],⟨areaIndex (0,7,8),true,(12873/100000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(12873/100000)⟩, ⟨areaIndex (0,2,8),true,(82633/500000)⟩, ⟨areaIndex (0,5,7),true,(95659/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(286369/500000)⟩, ⟨areaIndex (2,7,9),true,(11949/100000)⟩, ⟨areaIndex (4,7,9),true,(11597/100000)⟩,
   ⟨areaIndex (0,8,9),false,(164791/250000)⟩, ⟨areaIndex (4,8,9),true,(127973/1000000)⟩, ⟨areaIndex (1,3,8),false,(186499/250000)⟩,
   ⟨areaIndex (0,4,7),false,(294307/500000)⟩, ⟨areaIndex (2,5,9),false,(633187/1000000)⟩, ⟨areaIndex (2,4,5),false,(671543/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 21,[1, 365, 344],⟨areaIndex (0,2,4),true,(175633/500000)⟩⟩, .regular ⟨.polynomial 22,[366, 1, 334],⟨areaIndex (0,4,7),true,(31473/100000)⟩⟩,
   .regular ⟨.polynomial 36,[347, 6, 7],⟨areaIndex (2,4,9),true,(16423/50000)⟩⟩, .regular ⟨.polynomial 27,[379, 367, 377, 370, 16],⟨areaIndex (0,5,9),true,(27347/250000)⟩⟩,
   .regular ⟨.polynomial 28,[354, 369, 341, 3, 352, 371, 18],⟨areaIndex (2,5,8),true,(143143/1000000)⟩⟩, .regular ⟨.polynomial 7,[343, 367, 369, 342, 373, 339, 19],⟨areaIndex (5,8,9),true,(18231/125000)⟩⟩,
   .regular ⟨.polynomial 10,[350, 1, 340],⟨areaIndex (2,4,5),true,(329143/1000000)⟩⟩, .regular ⟨.polynomial 12,[341, 14, 1],⟨areaIndex (4,5,9),true,(366821/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[1],⟨areaIndex (2,4,9),false,(670857/1000000)⟩⟩, .regular ⟨.polynomial 15,[6],⟨areaIndex (2,4,5),false,(33577/50000)⟩⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (2,5,9),false,(633179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[1, 345, 6, 355, 2, 0],⟨areaIndex (2,8,9),false,(286367/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(286367/500000)⟩, ⟨areaIndex (2,5,9),false,(633179/1000000)⟩, ⟨areaIndex (2,4,5),false,(33577/50000)⟩,
   ⟨areaIndex (2,4,9),false,(670857/1000000)⟩, ⟨areaIndex (4,5,9),true,(366821/1000000)⟩, ⟨areaIndex (2,4,5),true,(329143/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(18231/125000)⟩, ⟨areaIndex (2,5,8),true,(143143/1000000)⟩, ⟨areaIndex (0,5,9),true,(27347/250000)⟩,
   ⟨areaIndex (2,4,9),true,(16423/50000)⟩, ⟨areaIndex (0,4,7),true,(31473/100000)⟩, ⟨areaIndex (0,2,4),true,(175633/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[0, 342, 16, 355, 383, 374, 8],⟨areaIndex (0,5,7),true,(95661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[338, 347, 350, 352, 382, 11, 0],⟨areaIndex (0,7,8),true,(128731/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[379, 0, 347],⟨areaIndex (0,4,7),true,(314731/1000000)⟩⟩, .regular ⟨.polynomial 37,[372, 12, 371, 8, 4],⟨areaIndex (1,2,4),true,(96587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[343, 21, 376, 1, 395, 0, 372],⟨areaIndex (1,2,7),true,(93379/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(93379/1000000)⟩, ⟨areaIndex (1,2,4),true,(96587/1000000)⟩, ⟨areaIndex (0,4,7),true,(314731/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(128731/1000000)⟩, ⟨areaIndex (0,5,7),true,(95661/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93379/1000000)⟩]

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
  have hsub : exported.all (state28.contains) = true := by decide +kernel
  intro e he
  exact hb29 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpmmStage0
