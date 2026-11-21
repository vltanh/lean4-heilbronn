module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_FH/rmpmpmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmpmpmmStage0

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
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,8) false, Bracket.fact (1,4,8) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .six 0 9 3 4 5 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 3 5 0 2 4 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 3 5 1 2 4 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 3 5 1 4 7 8

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 4 8 0 1 3 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .affine (0,1,3,7)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,2,4,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,3,4,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,4,8,9)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,2,4,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,4,7,8)

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (2,4,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (3,4,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def terms16 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[(1,3,4),(0,1,3)]), ((-20164/15625),[(1,3,4)]), ((20164/15625),[(0,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 3) (b := 4)
        (c := 5) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation23 : Relation := .fan (0,1,3) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,2,3) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,2,4) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,4,9) 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (2,3,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨3,0,5,8,9⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 0 4 2 3 5 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 0 4 3 5 8 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 3 7 0 1 4 5

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 5 8 0 1 3 4

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 7 9 0 2 3 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 7 9 2 3 5 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,3,7,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,3,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (2,3,4,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (3,5,7,9)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (4,5,8,9)

def clause44 : Clause := [(relation44.index facts false).getD []]

def terms45 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-1023/1000),[(1,3,5)]), ((-1023/1000),[(1,5,9)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation46 : Relation := .fan (0,3,4) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 2 4 0 1 3 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 5 8 0 2 3 4

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (1,3,5,7)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (1,3,5) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 7 9 0 3 5 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def terms55 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation56 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 7 9 1 2 3 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def terms58 : SignedPoly := [((1),[(1,2,8),(1,7,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,7)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 7) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   clause16_holds S hbox hs,
   clause17_holds S hbox hs,
   clause18_holds S hbox hs,
   clause19_holds S hbox hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   clause58_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 15, 10],⟨areaIndex (3,4,8),false,(79607/200000)⟩⟩, .regular ⟨.polynomial 1,[32, 20, 28, 27, 5],⟨areaIndex (3,4,8),true,(116627/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[27, 12, 23, 17, 2],⟨areaIndex (2,5,8),true,(13833/125000)⟩⟩, .regular ⟨.polynomial 3,[13, 42, 18, 39, 1, 37, 3],⟨areaIndex (0,8,9),true,(4297/40000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 19, 23, 46, 41, 29, 4],⟨areaIndex (0,2,8),true,(125473/1000000)⟩⟩, .regular ⟨.polynomial 5,[38, 20, 24, 35, 32, 30, 5],⟨areaIndex (1,2,8),true,(176901/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[34, 21, 14, 36, 33, 22, 6],⟨areaIndex (1,7,8),true,(125473/1000000)⟩⟩, .regular ⟨.polynomial 7,[57, 15, 36, 44, 48, 34, 6],⟨areaIndex (0,1,7),true,(54323/500000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 49, 37],⟨areaIndex (0,1,3),true,(147323/500000)⟩⟩, .regular ⟨.polynomial 9,[4, 46, 28],⟨areaIndex (0,2,4),true,(311473/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[50, 47, 8],⟨areaIndex (0,3,4),true,(302627/1000000)⟩⟩, .regular ⟨.polynomial 11,[48, 7, 18],⟨areaIndex (0,4,9),true,(11737/40000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(11737/40000)⟩, ⟨areaIndex (0,3,4),true,(302627/1000000)⟩, ⟨areaIndex (0,2,4),true,(311473/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(147323/500000)⟩, ⟨areaIndex (0,1,7),true,(54323/500000)⟩, ⟨areaIndex (1,7,8),true,(125473/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(176901/1000000)⟩, ⟨areaIndex (0,2,8),true,(125473/1000000)⟩, ⟨areaIndex (0,8,9),true,(4297/40000)⟩,
   ⟨areaIndex (2,5,8),true,(13833/125000)⟩, ⟨areaIndex (3,4,8),true,(116627/1000000)⟩, ⟨areaIndex (3,4,8),false,(79607/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[6, 39, 31],⟨areaIndex (1,2,4),true,(362901/1000000)⟩⟩, .regular ⟨.polynomial 13,[40, 6, 21],⟨areaIndex (1,4,7),true,(311473/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[33, 11, 24],⟨areaIndex (2,4,5),true,(37083/125000)⟩⟩, .regular ⟨.polynomial 15,[13, 30, 25],⟨areaIndex (3,4,5),true,(302627/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[5],⟨areaIndex (0,1,3),false,(697373/1000000)⟩⟩, .regular ⟨.polynomial 16,[8],⟨areaIndex (0,3,4),false,(352677/500000)⟩⟩,
   .regular ⟨.polynomial 17,[49],⟨areaIndex (0,1,4),false,(153/500)⟩⟩, .regular ⟨.polynomial 18,[28],⟨areaIndex (3,4,9),false,(601137/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4],⟨areaIndex (3,5,9),false,(57751/100000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (2,3,5),false,(697373/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[7],⟨areaIndex (2,3,4),false,(87917/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[6, 52, 64, 15, 72, 26],⟨areaIndex (1,4,7),false,(320843/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(320843/500000)⟩, ⟨areaIndex (2,3,4),false,(87917/125000)⟩, ⟨areaIndex (2,3,5),false,(697373/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(57751/100000)⟩, ⟨areaIndex (3,4,9),false,(601137/1000000)⟩, ⟨areaIndex (0,1,4),false,(153/500)⟩,
   ⟨areaIndex (0,3,4),false,(352677/500000)⟩, ⟨areaIndex (0,1,3),false,(697373/1000000)⟩, ⟨areaIndex (3,4,5),true,(302627/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(37083/125000)⟩, ⟨areaIndex (1,4,7),true,(311473/1000000)⟩, ⟨areaIndex (1,2,4),true,(362901/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[7, 53, 65, 16, 13, 55],⟨areaIndex (3,4,7),true,(132907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[1, 33, 18, 52, 56, 0],⟨areaIndex (3,4,8),true,(29961/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[26, 36, 41, 0, 17, 75, 74],⟨areaIndex (0,1,8),true,(127131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[27, 37, 42, 1, 73, 17, 71],⟨areaIndex (0,2,8),true,(157407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[28, 38, 43, 2, 67, 16, 62],⟨areaIndex (0,8,9),true,(154533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[29, 39, 44, 3, 6, 7],⟨areaIndex (2,3,8),false,(147529/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[30, 40, 45, 4, 55, 15],⟨areaIndex (2,5,8),true,(28369/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[31, 41, 46, 5, 11, 10],⟨areaIndex (3,8,9),false,(250283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,1, false⟩,[0, 38, 44, 45, 23, 5, 79],⟨areaIndex (0,1,7),true,(34201/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[1, 39, 45, 46, 79, 5, 76],⟨areaIndex (0,2,7),true,(139523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[2, 40, 46, 47, 59, 3, 52],⟨areaIndex (2,5,7),true,(156807/1000000)⟩⟩, .support 22 ⟨areaIndex (1,3,4), areaIndex (0,1,3), areaIndex (0,3,4), (20164/15625)⟩ [66, 18] ⟨areaIndex (0,3,4),true,(39871/125000)⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(39871/125000)⟩, ⟨areaIndex (2,5,7),true,(156807/1000000)⟩, ⟨areaIndex (0,2,7),true,(139523/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(34201/250000)⟩, ⟨areaIndex (3,8,9),false,(250283/500000)⟩, ⟨areaIndex (2,5,8),true,(28369/250000)⟩,
   ⟨areaIndex (2,3,8),false,(147529/250000)⟩, ⟨areaIndex (0,8,9),true,(154533/1000000)⟩, ⟨areaIndex (0,2,8),true,(157407/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(127131/1000000)⟩, ⟨areaIndex (3,4,8),true,(29961/250000)⟩, ⟨areaIndex (3,4,7),true,(132907/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 23,[3, 77, 65],⟨areaIndex (0,1,3),true,(80701/250000)⟩⟩, .regular ⟨.polynomial 24,[3, 78, 61],⟨areaIndex (0,2,3),true,(325523/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 75, 57],⟨areaIndex (0,2,4),true,(343407/1000000)⟩⟩, .regular ⟨.polynomial 26,[76, 10, 46],⟨areaIndex (0,4,9),true,(340533/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[64, 60, 15],⟨areaIndex (2,3,4),true,(318907/1000000)⟩⟩, .regular ⟨.polynomial 0,[15, 56, 51],⟨areaIndex (3,4,5),true,(76461/250000)⟩⟩,
   .regular ⟨.polynomial 28,[93, 80, 90, 3, 23],⟨areaIndex (0,2,5),true,(132633/1000000)⟩⟩, .regular ⟨.polynomial 29,[6, 81, 91, 7, 24],⟨areaIndex (0,3,5),true,(24381/125000)⟩⟩,
   .regular ⟨.polynomial 30,[92, 4, 91, 82, 25],⟨areaIndex (0,5,9),true,(1647/12500)⟩⟩, .regular ⟨.polynomial 31,[9, 74, 86, 76, 28],⟨areaIndex (3,4,7),true,(67543/500000)⟩⟩,
   .regular ⟨.polynomial 32,[2, 57, 85, 61, 25],⟨areaIndex (0,3,8),true,(69579/500000)⟩⟩, .regular ⟨.polynomial 33,[96, 5, 85, 78, 29],⟨areaIndex (1,4,5),true,(34333/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(34333/250000)⟩, ⟨areaIndex (0,3,8),true,(69579/500000)⟩, ⟨areaIndex (3,4,7),true,(67543/500000)⟩,
   ⟨areaIndex (0,5,9),true,(1647/12500)⟩, ⟨areaIndex (0,3,5),true,(24381/125000)⟩, ⟨areaIndex (0,2,5),true,(132633/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(76461/250000)⟩, ⟨areaIndex (2,3,4),true,(318907/1000000)⟩, ⟨areaIndex (0,4,9),true,(340533/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(343407/1000000)⟩, ⟨areaIndex (0,2,3),true,(325523/1000000)⟩, ⟨areaIndex (0,1,3),true,(80701/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 1,[79, 67, 75, 7, 52],⟨areaIndex (3,4,8),true,(12141/100000)⟩⟩, .regular ⟨.polynomial 34,[74, 86, 64, 10, 72, 87, 31],⟨areaIndex (2,5,8),true,(136907/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[65, 10, 61, 88, 64, 87, 32],⟨areaIndex (5,8,9),true,(11847/100000)⟩⟩, .regular ⟨.polynomial 5,[38, 66, 70, 81, 78, 76, 51],⟨areaIndex (1,2,8),true,(190261/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[38, 67, 60, 82, 79, 68, 52],⟨areaIndex (1,7,8),true,(32661/250000)⟩⟩, .regular ⟨.polynomial 36,[5, 94, 91, 82, 101, 7, 34],⟨areaIndex (3,5,7),true,(55529/500000)⟩⟩,
   .regular ⟨.polynomial 37,[17, 64, 85, 89, 103, 69, 36],⟨areaIndex (1,5,8),true,(37/250)⟩⟩, .regular ⟨.polynomial 38,[17, 61, 8, 72, 27, 67, 25],⟨areaIndex (0,7,9),true,(49019/500000)⟩⟩,
   .regular ⟨.polynomial 39,[81, 62, 71, 73, 6, 68, 26],⟨areaIndex (5,7,9),true,(50893/500000)⟩⟩, .regular ⟨.polynomial 10,[10, 94, 8],⟨areaIndex (0,3,4),true,(11049/31250)⟩⟩,
   .regular ⟨.polynomial 40,[99, 2, 70],⟨areaIndex (0,3,9),true,(142019/500000)⟩⟩, .regular ⟨.polynomial 12,[7, 86, 78],⟨areaIndex (1,2,4),true,(376261/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(376261/1000000)⟩, ⟨areaIndex (0,3,9),true,(142019/500000)⟩, ⟨areaIndex (0,3,4),true,(11049/31250)⟩,
   ⟨areaIndex (5,7,9),true,(50893/500000)⟩, ⟨areaIndex (0,7,9),true,(49019/500000)⟩, ⟨areaIndex (1,5,8),true,(37/250)⟩,
   ⟨areaIndex (3,5,7),true,(55529/500000)⟩, ⟨areaIndex (1,7,8),true,(32661/250000)⟩, ⟨areaIndex (1,2,8),true,(190261/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(11847/100000)⟩, ⟨areaIndex (2,5,8),true,(136907/1000000)⟩, ⟨areaIndex (3,4,8),true,(12141/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[89, 7, 73],⟨areaIndex (1,3,8),true,(79161/250000)⟩⟩, .regular ⟨.polynomial 13,[88, 8, 69],⟨areaIndex (1,4,7),true,(79161/250000)⟩⟩,
   .regular ⟨.polynomial 42,[86, 82, 16],⟨areaIndex (2,3,4),true,(160543/500000)⟩⟩, .regular ⟨.polynomial 14,[82, 13, 73],⟨areaIndex (2,4,5),true,(322907/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[15, 79, 74],⟨areaIndex (3,4,5),true,(30741/100000)⟩⟩, .regular ⟨.polynomial 43,[11, 77, 8],⟨areaIndex (3,5,9),true,(76461/250000)⟩⟩,
   .regular ⟨.polynomial 44,[76, 73, 15],⟨areaIndex (4,5,9),true,(30447/100000)⟩⟩, .regular ⟨.polynomial 16,[9],⟨areaIndex (0,1,3),false,(20201/31250)⟩⟩,
   .regular ⟨.polynomial 16,[31],⟨areaIndex (0,3,4),false,(169299/250000)⟩⟩, .regular ⟨.polynomial 18,[2],⟨areaIndex (3,4,9),false,(575667/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5],⟨areaIndex (3,5,9),false,(572727/1000000)⟩⟩, .regular ⟨.polynomial 19,[5],⟨areaIndex (3,4,5),false,(574293/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(574293/1000000)⟩, ⟨areaIndex (3,5,9),false,(572727/1000000)⟩, ⟨areaIndex (3,4,9),false,(575667/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(169299/250000)⟩, ⟨areaIndex (0,1,3),false,(20201/31250)⟩, ⟨areaIndex (4,5,9),true,(30447/100000)⟩,
   ⟨areaIndex (3,5,9),true,(76461/250000)⟩, ⟨areaIndex (3,4,5),true,(30741/100000)⟩, ⟨areaIndex (2,4,5),true,(322907/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(160543/500000)⟩, ⟨areaIndex (1,4,7),true,(79161/250000)⟩, ⟨areaIndex (1,3,8),true,(79161/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.support 45 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [102, 1] ⟨areaIndex (1,5,9),true,(91543/500000)⟩, .regular ⟨.polynomial 20,[8],⟨areaIndex (2,3,5),false,(69259/100000)⟩⟩,
   .regular ⟨.polynomial 21,[10],⟨areaIndex (2,3,4),false,(677093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[7, 104, 116, 42, 124, 78],⟨areaIndex (1,4,7),false,(310889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[8, 105, 117, 43, 18, 107],⟨areaIndex (3,4,7),true,(15071/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[81, 96, 104, 25, 108, 14],⟨areaIndex (3,4,8),true,(121671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[81, 0, 105, 17, 126, 34, 116],⟨areaIndex (0,5,8),true,(25903/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[3, 87, 26, 106, 110, 2],⟨areaIndex (3,4,8),true,(15793/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[6, 26, 45, 104, 131, 43, 128],⟨areaIndex (0,1,7),true,(145029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[9, 91, 96, 1, 43, 42, 38],⟨areaIndex (0,2,8),true,(198001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[10, 92, 97, 2, 23, 42, 37],⟨areaIndex (0,8,9),true,(190227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[11, 93, 98, 3, 8, 9],⟨areaIndex (2,3,8),false,(144481/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(144481/250000)⟩, ⟨areaIndex (0,8,9),true,(190227/1000000)⟩, ⟨areaIndex (0,2,8),true,(198001/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(145029/1000000)⟩, ⟨areaIndex (3,4,8),true,(15793/125000)⟩, ⟨areaIndex (0,5,8),true,(25903/250000)⟩,
   ⟨areaIndex (3,4,8),true,(121671/1000000)⟩, ⟨areaIndex (3,4,7),true,(15071/100000)⟩, ⟨areaIndex (1,4,7),false,(310889/500000)⟩,
   ⟨areaIndex (2,3,4),false,(677093/1000000)⟩, ⟨areaIndex (2,3,5),false,(69259/100000)⟩, ⟨areaIndex (1,5,9),true,(91543/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[12, 94, 99, 4, 14, 13],⟨areaIndex (3,8,9),false,(240899/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[0, 91, 97, 98, 47, 3, 128],⟨areaIndex (0,2,7),true,(158151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[1, 92, 98, 99, 116, 31, 13],⟨areaIndex (1,5,7),true,(206497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[2, 93, 99, 100, 112, 37, 105],⟨areaIndex (2,5,7),true,(20477/125000)⟩⟩,
   .regular ⟨.polynomial 23,[7, 129, 117],⟨areaIndex (0,1,3),true,(331029/1000000)⟩⟩, .regular ⟨.polynomial 24,[3, 130, 113],⟨areaIndex (0,2,3),true,(344151/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 127, 109],⟨areaIndex (0,2,4),true,(384001/1000000)⟩⟩, .regular ⟨.polynomial 46,[44, 128, 11],⟨areaIndex (0,3,4),true,(179251/500000)⟩⟩,
   .regular ⟨.polynomial 26,[129, 9, 99],⟨areaIndex (0,4,9),true,(376227/1000000)⟩⟩, .regular ⟨.polynomial 27,[117, 113, 16],⟨areaIndex (2,3,4),true,(33671/100000)⟩⟩,
   .regular ⟨.polynomial 0,[14, 109, 104],⟨areaIndex (3,4,5),true,(39043/125000)⟩⟩, .regular ⟨.polynomial 28,[146, 133, 143, 4, 76],⟨areaIndex (0,2,5),true,(14497/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(14497/100000)⟩, ⟨areaIndex (3,4,5),true,(39043/125000)⟩, ⟨areaIndex (2,3,4),true,(33671/100000)⟩,
   ⟨areaIndex (0,4,9),true,(376227/1000000)⟩, ⟨areaIndex (0,3,4),true,(179251/500000)⟩, ⟨areaIndex (0,2,4),true,(384001/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(344151/1000000)⟩, ⟨areaIndex (0,1,3),true,(331029/1000000)⟩, ⟨areaIndex (2,5,7),true,(20477/125000)⟩,
   ⟨areaIndex (1,5,7),true,(206497/1000000)⟩, ⟨areaIndex (0,2,7),true,(158151/1000000)⟩, ⟨areaIndex (3,8,9),false,(240899/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 29,[7, 134, 144, 4, 77],⟨areaIndex (0,3,5),true,(209563/1000000)⟩⟩, .regular ⟨.polynomial 30,[145, 4, 144, 135, 78],⟨areaIndex (0,5,9),true,(8913/62500)⟩⟩,
   .regular ⟨.polynomial 47,[9, 50, 146, 129, 100],⟨areaIndex (0,1,4),true,(55547/500000)⟩⟩, .regular ⟨.polynomial 48,[39, 121, 131, 5, 104],⟨areaIndex (2,4,9),true,(47771/500000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 129, 141, 131, 32],⟨areaIndex (3,4,7),true,(151419/1000000)⟩⟩, .regular ⟨.polynomial 32,[4, 112, 42, 116, 30],⟨areaIndex (0,3,8),true,(148209/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 7, 140, 133, 33],⟨areaIndex (1,4,5),true,(146547/1000000)⟩⟩, .regular ⟨.polynomial 49,[134, 111, 130, 2, 27],⟨areaIndex (3,4,8),true,(2529/20000)⟩⟩,
   .regular ⟨.polynomial 35,[119, 11, 115, 142, 38, 141, 35],⟨areaIndex (5,8,9),true,(8249/62500)⟩⟩, .regular ⟨.polynomial 50,[16, 125, 134, 14, 146, 45, 30],⟨areaIndex (0,1,7),true,(14989/100000)⟩⟩,
   .regular ⟨.polynomial 5,[46, 121, 125, 136, 133, 131, 34],⟨areaIndex (1,2,8),true,(48913/250000)⟩⟩, .regular ⟨.polynomial 6,[45, 122, 115, 137, 134, 53, 35],⟨areaIndex (1,7,8),true,(136621/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(136621/1000000)⟩, ⟨areaIndex (1,2,8),true,(48913/250000)⟩, ⟨areaIndex (0,1,7),true,(14989/100000)⟩,
   ⟨areaIndex (5,8,9),true,(8249/62500)⟩, ⟨areaIndex (3,4,8),true,(2529/20000)⟩, ⟨areaIndex (1,4,5),true,(146547/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(148209/1000000)⟩, ⟨areaIndex (3,4,7),true,(151419/1000000)⟩, ⟨areaIndex (2,4,9),true,(47771/500000)⟩,
   ⟨areaIndex (0,1,4),true,(55547/500000)⟩, ⟨areaIndex (0,5,9),true,(8913/62500)⟩, ⟨areaIndex (0,3,5),true,(209563/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 36,[5, 149, 146, 137, 156, 7, 89],⟨areaIndex (3,5,7),true,(118823/1000000)⟩⟩, .regular ⟨.polynomial 37,[20, 119, 140, 30, 10, 124, 40],⟨areaIndex (1,5,8),true,(1669/10000)⟩⟩,
   .regular ⟨.polynomial 51,[20, 120, 16, 31, 19, 125, 41],⟨areaIndex (2,5,8),true,(75757/500000)⟩⟩, .regular ⟨.polynomial 38,[21, 117, 9, 128, 29, 123, 27],⟨areaIndex (0,7,9),true,(111093/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[137, 118, 127, 129, 1, 124, 28],⟨areaIndex (5,7,9),true,(26571/250000)⟩⟩, .regular ⟨.polynomial 8,[7, 154, 142],⟨areaIndex (0,1,3),true,(33589/100000)⟩⟩,
   .regular ⟨.polynomial 10,[12, 151, 10],⟨areaIndex (0,3,4),true,(367659/1000000)⟩⟩, .regular ⟨.polynomial 40,[156, 3, 127],⟨areaIndex (0,3,9),true,(297093/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[9, 143, 135],⟨areaIndex (1,2,4),true,(95413/250000)⟩⟩, .regular ⟨.polynomial 52,[146, 30, 8],⟨areaIndex (1,3,5),true,(5229/12500)⟩⟩,
   .regular ⟨.polynomial 41,[147, 10, 131],⟨areaIndex (1,3,8),true,(322621/1000000)⟩⟩, .regular ⟨.polynomial 13,[146, 11, 127],⟨areaIndex (1,4,7),true,(322621/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(322621/1000000)⟩, ⟨areaIndex (1,3,8),true,(322621/1000000)⟩, ⟨areaIndex (1,3,5),true,(5229/12500)⟩,
   ⟨areaIndex (1,2,4),true,(95413/250000)⟩, ⟨areaIndex (0,3,9),true,(297093/1000000)⟩, ⟨areaIndex (0,3,4),true,(367659/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(33589/100000)⟩, ⟨areaIndex (5,7,9),true,(26571/250000)⟩, ⟨areaIndex (0,7,9),true,(111093/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(75757/500000)⟩, ⟨areaIndex (1,5,8),true,(1669/10000)⟩, ⟨areaIndex (3,5,7),true,(118823/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 14,[139, 9, 130],⟨areaIndex (2,4,5),true,(168757/500000)⟩⟩, .regular ⟨.polynomial 15,[17, 136, 131],⟨areaIndex (3,4,5),true,(6249/20000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 134, 9],⟨areaIndex (3,5,9),true,(318107/1000000)⟩⟩, .regular ⟨.polynomial 44,[133, 130, 18],⟨areaIndex (4,5,9),true,(9937/31250)⟩⟩,
   .regular ⟨.polynomial 16,[9],⟨areaIndex (0,1,3),false,(632341/1000000)⟩⟩, .regular ⟨.polynomial 16,[11],⟨areaIndex (0,3,4),false,(66411/100000)⟩⟩,
   .regular ⟨.polynomial 17,[27],⟨areaIndex (1,3,4),false,(444453/500000)⟩⟩, .regular ⟨.polynomial 18,[3],⟨areaIndex (3,4,9),false,(562153/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[6],⟨areaIndex (3,5,9),false,(567687/1000000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (3,4,5),false,(56203/100000)⟩⟩,
   .support 45 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [12, 1] ⟨areaIndex (1,5,9),true,(23273/125000)⟩, .regular ⟨.polynomial 20,[9],⟨areaIndex (2,3,5),false,(13751/20000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(13751/20000)⟩, ⟨areaIndex (1,5,9),true,(23273/125000)⟩, ⟨areaIndex (3,4,5),false,(56203/100000)⟩,
   ⟨areaIndex (3,5,9),false,(567687/1000000)⟩, ⟨areaIndex (3,4,9),false,(562153/1000000)⟩, ⟨areaIndex (1,3,4),false,(444453/500000)⟩,
   ⟨areaIndex (0,3,4),false,(66411/100000)⟩, ⟨areaIndex (0,1,3),false,(632341/1000000)⟩, ⟨areaIndex (4,5,9),true,(9937/31250)⟩,
   ⟨areaIndex (3,5,9),true,(318107/1000000)⟩, ⟨areaIndex (3,4,5),true,(6249/20000)⟩, ⟨areaIndex (2,4,5),true,(168757/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 21,[11],⟨areaIndex (2,3,4),false,(331243/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[8, 162, 174, 27, 34, 6],⟨areaIndex (1,4,7),false,(6111/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[9, 163, 175, 28, 19, 165],⟨areaIndex (3,4,7),true,(7807/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[8, 0, 15, 164, 167, 157, 35],⟨areaIndex (2,7,9),true,(18653/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[9, 32, 163, 17, 184, 39, 174],⟨areaIndex (0,5,8),true,(21039/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[3, 145, 29, 164, 168, 2],⟨areaIndex (3,4,8),true,(64689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[6, 29, 50, 162, 189, 24, 186],⟨areaIndex (0,1,7),true,(150871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[9, 149, 154, 1, 49, 48, 43],⟨areaIndex (0,2,8),true,(217481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[10, 150, 155, 2, 24, 47, 42],⟨areaIndex (0,8,9),true,(51707/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[11, 151, 156, 3, 8, 9],⟨areaIndex (2,3,8),false,(569633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[12, 152, 157, 4, 14, 13],⟨areaIndex (3,8,9),false,(118209/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[0, 149, 155, 156, 53, 3, 186],⟨areaIndex (0,2,7),true,(166881/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(166881/1000000)⟩, ⟨areaIndex (3,8,9),false,(118209/250000)⟩, ⟨areaIndex (2,3,8),false,(569633/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(51707/250000)⟩, ⟨areaIndex (0,2,8),true,(217481/1000000)⟩, ⟨areaIndex (0,1,7),true,(150871/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(64689/500000)⟩, ⟨areaIndex (0,5,8),true,(21039/200000)⟩, ⟨areaIndex (2,7,9),true,(18653/200000)⟩,
   ⟨areaIndex (3,4,7),true,(7807/50000)⟩, ⟨areaIndex (1,4,7),false,(6111/10000)⟩, ⟨areaIndex (2,3,4),false,(331243/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[1, 150, 156, 157, 26, 34, 13],⟨areaIndex (1,5,7),true,(220143/1000000)⟩⟩, .regular ⟨.polynomial 23,[6, 186, 174],⟨areaIndex (0,1,3),true,(336871/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[2, 187, 170],⟨areaIndex (0,2,3),true,(352881/1000000)⟩⟩, .regular ⟨.polynomial 25,[7, 184, 166],⟨areaIndex (0,2,4),true,(403481/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[46, 185, 10],⟨areaIndex (0,3,4),true,(370587/1000000)⟩⟩, .regular ⟨.polynomial 26,[186, 8, 156],⟨areaIndex (0,4,9),true,(98207/250000)⟩⟩,
   .regular ⟨.polynomial 53,[179, 5, 41],⟨areaIndex (1,3,5),true,(215983/500000)⟩⟩, .regular ⟨.polynomial 27,[175, 171, 16],⟨areaIndex (2,3,4),true,(17107/50000)⟩⟩,
   .regular ⟨.polynomial 0,[14, 167, 162],⟨areaIndex (3,4,5),true,(157689/500000)⟩⟩, .regular ⟨.polynomial 28,[204, 191, 201, 5, 134],⟨areaIndex (0,2,5),true,(150891/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 192, 202, 5, 135],⟨areaIndex (0,3,5),true,(215011/1000000)⟩⟩, .regular ⟨.polynomial 30,[203, 5, 202, 193, 136],⟨areaIndex (0,5,9),true,(147653/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(147653/1000000)⟩, ⟨areaIndex (0,3,5),true,(215011/1000000)⟩, ⟨areaIndex (0,2,5),true,(150891/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(157689/500000)⟩, ⟨areaIndex (2,3,4),true,(17107/50000)⟩, ⟨areaIndex (1,3,5),true,(215983/500000)⟩,
   ⟨areaIndex (0,4,9),true,(98207/250000)⟩, ⟨areaIndex (0,3,4),true,(370587/1000000)⟩, ⟨areaIndex (0,2,4),true,(403481/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(352881/1000000)⟩, ⟨areaIndex (0,1,3),true,(336871/1000000)⟩, ⟨areaIndex (1,5,7),true,(220143/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 47,[10, 53, 204, 187, 158],⟨areaIndex (0,1,4),true,(719/6250)⟩⟩, .regular ⟨.polynomial 48,[40, 179, 189, 5, 162],⟨areaIndex (2,4,9),true,(3031/31250)⟩⟩,
   .regular ⟨.polynomial 31,[9, 187, 199, 189, 33],⟨areaIndex (3,4,7),true,(156571/1000000)⟩⟩, .regular ⟨.polynomial 32,[4, 170, 43, 174, 30],⟨areaIndex (0,3,8),true,(154341/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 7, 198, 191, 34],⟨areaIndex (1,4,5),true,(18977/125000)⟩⟩, .regular ⟨.polynomial 49,[192, 169, 188, 2, 27],⟨areaIndex (3,4,8),true,(129443/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[177, 12, 173, 200, 39, 199, 36],⟨areaIndex (5,8,9),true,(138627/1000000)⟩⟩, .regular ⟨.polynomial 50,[17, 183, 192, 15, 204, 46, 30],⟨areaIndex (0,1,7),true,(157507/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[47, 179, 183, 13, 191, 189, 34],⟨areaIndex (1,2,8),true,(203461/1000000)⟩⟩, .regular ⟨.polynomial 6,[45, 180, 173, 14, 192, 56, 35],⟨areaIndex (1,7,8),true,(36131/250000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 207, 204, 195, 214, 7, 147],⟨areaIndex (3,5,7),true,(12199/100000)⟩⟩, .regular ⟨.polynomial 37,[21, 177, 198, 30, 10, 182, 41],⟨areaIndex (1,5,8),true,(173213/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(173213/1000000)⟩, ⟨areaIndex (3,5,7),true,(12199/100000)⟩, ⟨areaIndex (1,7,8),true,(36131/250000)⟩,
   ⟨areaIndex (1,2,8),true,(203461/1000000)⟩, ⟨areaIndex (0,1,7),true,(157507/1000000)⟩, ⟨areaIndex (5,8,9),true,(138627/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(129443/1000000)⟩, ⟨areaIndex (1,4,5),true,(18977/125000)⟩, ⟨areaIndex (0,3,8),true,(154341/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(156571/1000000)⟩, ⟨areaIndex (2,4,9),true,(3031/31250)⟩, ⟨areaIndex (0,1,4),true,(719/6250)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 51,[21, 178, 16, 31, 20, 183, 42],⟨areaIndex (2,5,8),true,(160113/1000000)⟩⟩, .regular ⟨.polynomial 38,[22, 175, 9, 33, 29, 181, 27],⟨areaIndex (0,7,9),true,(29597/250000)⟩⟩,
   .regular ⟨.polynomial 39,[195, 176, 185, 34, 1, 182, 28],⟨areaIndex (5,7,9),true,(54639/500000)⟩⟩, .regular ⟨.polynomial 8,[7, 212, 200],⟨areaIndex (0,1,3),true,(343507/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[12, 209, 10],⟨areaIndex (0,3,4),true,(23549/62500)⟩⟩, .regular ⟨.polynomial 40,[214, 3, 185],⟨areaIndex (0,3,9),true,(76097/250000)⟩⟩,
   .regular ⟨.polynomial 12,[9, 201, 193],⟨areaIndex (1,2,4),true,(389461/1000000)⟩⟩, .regular ⟨.polynomial 52,[204, 30, 8],⟨areaIndex (1,3,5),true,(435133/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[205, 10, 189],⟨areaIndex (1,3,8),true,(82631/250000)⟩⟩, .regular ⟨.polynomial 13,[204, 11, 185],⟨areaIndex (1,4,7),true,(82631/250000)⟩⟩,
   .regular ⟨.polynomial 14,[197, 9, 188],⟨areaIndex (2,4,5),true,(346113/1000000)⟩⟩, .regular ⟨.polynomial 15,[17, 194, 189],⟨areaIndex (3,4,5),true,(315443/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(315443/1000000)⟩, ⟨areaIndex (2,4,5),true,(346113/1000000)⟩, ⟨areaIndex (1,4,7),true,(82631/250000)⟩,
   ⟨areaIndex (1,3,8),true,(82631/250000)⟩, ⟨areaIndex (1,3,5),true,(435133/1000000)⟩, ⟨areaIndex (1,2,4),true,(389461/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(76097/250000)⟩, ⟨areaIndex (0,3,4),true,(23549/62500)⟩, ⟨areaIndex (0,1,3),true,(343507/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(54639/500000)⟩, ⟨areaIndex (0,7,9),true,(29597/250000)⟩, ⟨areaIndex (2,5,8),true,(160113/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 43,[13, 192, 9],⟨areaIndex (3,5,9),true,(81067/250000)⟩⟩, .regular ⟨.polynomial 44,[191, 188, 18],⟨areaIndex (4,5,9),true,(324627/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[9],⟨areaIndex (0,1,3),false,(38951/62500)⟩⟩, .regular ⟨.polynomial 16,[11],⟨areaIndex (0,3,4),false,(656493/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[27],⟨areaIndex (1,3,4),false,(5531/6250)⟩⟩, .regular ⟨.polynomial 18,[3],⟨areaIndex (3,4,9),false,(55551/100000)⟩⟩,
   .regular ⟨.polynomial 19,[6],⟨areaIndex (3,5,9),false,(282347/500000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (3,4,5),false,(555869/1000000)⟩⟩,
   .support 45 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [12, 1] ⟨areaIndex (1,5,9),true,(9747/50000)⟩, .regular ⟨.polynomial 20,[9],⟨areaIndex (2,3,5),false,(684557/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[11],⟨areaIndex (2,3,4),false,(653887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[8, 220, 232, 27, 34, 6],⟨areaIndex (1,4,7),false,(150919/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(150919/250000)⟩, ⟨areaIndex (2,3,4),false,(653887/1000000)⟩, ⟨areaIndex (2,3,5),false,(684557/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(9747/50000)⟩, ⟨areaIndex (3,4,5),false,(555869/1000000)⟩, ⟨areaIndex (3,5,9),false,(282347/500000)⟩,
   ⟨areaIndex (3,4,9),false,(55551/100000)⟩, ⟨areaIndex (1,3,4),false,(5531/6250)⟩, ⟨areaIndex (0,3,4),false,(656493/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(38951/62500)⟩, ⟨areaIndex (4,5,9),true,(324627/1000000)⟩, ⟨areaIndex (3,5,9),true,(81067/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[9, 221, 233, 28, 19, 223],⟨areaIndex (3,4,7),true,(39947/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[8, 0, 15, 222, 225, 215, 35],⟨areaIndex (2,7,9),true,(93419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[9, 32, 221, 17, 242, 39, 232],⟨areaIndex (0,5,8),true,(52911/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[3, 203, 29, 222, 226, 2],⟨areaIndex (3,4,8),true,(131531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[8, 206, 211, 0, 49, 48, 42],⟨areaIndex (0,2,8),true,(3546/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[9, 207, 212, 1, 23, 47, 41],⟨areaIndex (0,8,9),true,(107447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[10, 208, 213, 2, 7, 8],⟨areaIndex (2,3,8),false,(17653/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[11, 209, 214, 3, 13, 12],⟨areaIndex (3,8,9),false,(468681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[0, 206, 212, 213, 53, 3, 243],⟨areaIndex (0,2,7),true,(85573/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[1, 207, 213, 214, 25, 33, 12],⟨areaIndex (1,5,7),true,(28687/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, true⟩,[2, 208, 214, 215, 217, 15],⟨areaIndex (3,5,7),false,(322137/1000000)⟩⟩, .regular ⟨.polynomial 24,[2, 244, 227],⟨areaIndex (0,2,3),true,(178573/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(178573/500000)⟩, ⟨areaIndex (3,5,7),false,(322137/1000000)⟩, ⟨areaIndex (1,5,7),true,(28687/125000)⟩,
   ⟨areaIndex (0,2,7),true,(85573/500000)⟩, ⟨areaIndex (3,8,9),false,(468681/1000000)⟩, ⟨areaIndex (2,3,8),false,(17653/31250)⟩,
   ⟨areaIndex (0,8,9),true,(107447/500000)⟩, ⟨areaIndex (0,2,8),true,(3546/15625)⟩, ⟨areaIndex (3,4,8),true,(131531/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(52911/500000)⟩, ⟨areaIndex (2,7,9),true,(93419/1000000)⟩, ⟨areaIndex (3,4,7),true,(39947/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 25,[7, 241, 223],⟨areaIndex (0,2,4),true,(25809/62500)⟩⟩, .regular ⟨.polynomial 46,[45, 242, 9],⟨areaIndex (0,3,4),true,(47359/125000)⟩⟩,
   .regular ⟨.polynomial 26,[243, 8, 213],⟨areaIndex (0,4,9),true,(200447/500000)⟩⟩, .regular ⟨.polynomial 53,[236, 5, 40],⟨areaIndex (1,3,5),true,(222243/500000)⟩⟩,
   .regular ⟨.polynomial 27,[232, 228, 15],⟨areaIndex (2,3,4),true,(86447/250000)⟩⟩, .regular ⟨.polynomial 0,[13, 224, 219],⟨areaIndex (3,4,5),true,(317531/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[261, 248, 258, 5, 191],⟨areaIndex (0,2,5),true,(153767/1000000)⟩⟩, .regular ⟨.polynomial 29,[39, 249, 259, 5, 192],⟨areaIndex (0,3,5),true,(109773/500000)⟩⟩,
   .regular ⟨.polynomial 30,[260, 5, 259, 250, 193],⟨areaIndex (0,5,9),true,(30021/200000)⟩⟩, .regular ⟨.polynomial 47,[41, 52, 261, 244, 215],⟨areaIndex (0,1,4),true,(2357/20000)⟩⟩,
   .regular ⟨.polynomial 48,[39, 236, 246, 5, 219],⟨areaIndex (2,4,9),true,(98527/1000000)⟩⟩, .regular ⟨.polynomial 31,[9, 244, 256, 246, 32],⟨areaIndex (3,4,7),true,(1601/10000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(1601/10000)⟩, ⟨areaIndex (2,4,9),true,(98527/1000000)⟩, ⟨areaIndex (0,1,4),true,(2357/20000)⟩,
   ⟨areaIndex (0,5,9),true,(30021/200000)⟩, ⟨areaIndex (0,3,5),true,(109773/500000)⟩, ⟨areaIndex (0,2,5),true,(153767/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(317531/1000000)⟩, ⟨areaIndex (2,3,4),true,(86447/250000)⟩, ⟨areaIndex (1,3,5),true,(222243/500000)⟩,
   ⟨areaIndex (0,4,9),true,(200447/500000)⟩, ⟨areaIndex (0,3,4),true,(47359/125000)⟩, ⟨areaIndex (0,2,4),true,(25809/62500)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 32,[4, 227, 42, 231, 29],⟨areaIndex (0,3,8),true,(158601/1000000)⟩⟩, .regular ⟨.polynomial 33,[3, 7, 255, 248, 33],⟨areaIndex (1,4,5),true,(77657/500000)⟩⟩,
   .regular ⟨.polynomial 49,[249, 226, 245, 2, 26],⟨areaIndex (3,4,8),true,(131579/1000000)⟩⟩, .regular ⟨.polynomial 35,[234, 12, 230, 257, 38, 256, 35],⟨areaIndex (5,8,9),true,(142251/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[48, 240, 249, 15, 261, 45, 29],⟨areaIndex (0,1,7),true,(81489/500000)⟩⟩, .regular ⟨.polynomial 5,[46, 236, 240, 13, 248, 246, 33],⟨areaIndex (1,2,8),true,(209117/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[44, 237, 230, 14, 249, 55, 34],⟨areaIndex (1,7,8),true,(150073/1000000)⟩⟩, .regular ⟨.polynomial 36,[5, 264, 261, 252, 271, 7, 20],⟨areaIndex (0,1,4),true,(117907/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 265, 262, 253, 272, 8, 205],⟨areaIndex (3,5,7),true,(993/8000)⟩⟩, .regular ⟨.polynomial 37,[53, 235, 256, 30, 1, 240, 41],⟨areaIndex (1,5,8),true,(11077/62500)⟩⟩,
   .regular ⟨.polynomial 51,[22, 236, 17, 31, 21, 241, 42],⟨areaIndex (2,5,8),true,(16483/100000)⟩⟩, .regular ⟨.polynomial 38,[23, 233, 10, 33, 30, 239, 28],⟨areaIndex (0,7,9),true,(30597/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(30597/250000)⟩, ⟨areaIndex (2,5,8),true,(16483/100000)⟩, ⟨areaIndex (1,5,8),true,(11077/62500)⟩,
   ⟨areaIndex (3,5,7),true,(993/8000)⟩, ⟨areaIndex (0,1,4),true,(117907/1000000)⟩, ⟨areaIndex (1,7,8),true,(150073/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(209117/1000000)⟩, ⟨areaIndex (0,1,7),true,(81489/500000)⟩, ⟨areaIndex (5,8,9),true,(142251/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(131579/1000000)⟩, ⟨areaIndex (1,4,5),true,(77657/500000)⟩, ⟨areaIndex (0,3,8),true,(158601/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 39,[253, 234, 243, 34, 1, 240, 29],⟨areaIndex (5,7,9),true,(110997/1000000)⟩⟩, .regular ⟨.polynomial 8,[8, 270, 258],⟨areaIndex (0,1,3),true,(174489/500000)⟩⟩,
   .regular ⟨.polynomial 10,[13, 267, 11],⟨areaIndex (0,3,4),true,(19159/50000)⟩⟩, .regular ⟨.polynomial 40,[272, 3, 243],⟨areaIndex (0,3,9),true,(77097/250000)⟩⟩,
   .regular ⟨.polynomial 12,[10, 259, 251],⟨areaIndex (1,2,4),true,(395117/1000000)⟩⟩, .regular ⟨.polynomial 52,[262, 31, 8],⟨areaIndex (1,3,5),true,(446621/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[263, 11, 247],⟨areaIndex (1,3,8),true,(336073/1000000)⟩⟩, .regular ⟨.polynomial 13,[262, 12, 243],⟨areaIndex (1,4,7),true,(336073/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[255, 9, 246],⟨areaIndex (2,4,5),true,(35083/100000)⟩⟩, .regular ⟨.polynomial 15,[18, 252, 247],⟨areaIndex (3,4,5),true,(317579/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 250, 9],⟨areaIndex (3,5,9),true,(164061/500000)⟩⟩, .regular ⟨.polynomial 44,[249, 246, 19],⟨areaIndex (4,5,9),true,(328251/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(328251/1000000)⟩, ⟨areaIndex (3,5,9),true,(164061/500000)⟩, ⟨areaIndex (3,4,5),true,(317579/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(35083/100000)⟩, ⟨areaIndex (1,4,7),true,(336073/1000000)⟩, ⟨areaIndex (1,3,8),true,(336073/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(446621/1000000)⟩, ⟨areaIndex (1,2,4),true,(395117/1000000)⟩, ⟨areaIndex (0,3,9),true,(77097/250000)⟩,
   ⟨areaIndex (0,3,4),true,(19159/50000)⟩, ⟨areaIndex (0,1,3),true,(174489/500000)⟩, ⟨areaIndex (5,7,9),true,(110997/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 16,[9],⟨areaIndex (0,1,3),false,(30841/50000)⟩⟩, .regular ⟨.polynomial 16,[11],⟨areaIndex (0,3,4),false,(325511/500000)⟩⟩,
   .regular ⟨.polynomial 17,[18],⟨areaIndex (1,3,4),false,(882093/1000000)⟩⟩, .regular ⟨.polynomial 18,[3],⟨areaIndex (3,4,9),false,(275943/500000)⟩⟩,
   .regular ⟨.polynomial 19,[6],⟨areaIndex (3,5,9),false,(281279/500000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (3,4,5),false,(110403/200000)⟩⟩,
   .support 45 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [12, 1] ⟨areaIndex (1,5,9),true,(201019/1000000)⟩, .regular ⟨.polynomial 20,[9],⟨areaIndex (2,3,5),false,(682421/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[11],⟨areaIndex (2,3,4),false,(64917/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[8, 278, 290, 28, 25, 6],⟨areaIndex (1,4,7),false,(149581/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[9, 279, 291, 29, 19, 281],⟨areaIndex (3,4,7),true,(16241/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[8, 0, 15, 280, 283, 273, 36],⟨areaIndex (2,7,9),true,(46791/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(46791/500000)⟩, ⟨areaIndex (3,4,7),true,(16241/100000)⟩, ⟨areaIndex (1,4,7),false,(149581/250000)⟩,
   ⟨areaIndex (2,3,4),false,(64917/100000)⟩, ⟨areaIndex (2,3,5),false,(682421/1000000)⟩, ⟨areaIndex (1,5,9),true,(201019/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(110403/200000)⟩, ⟨areaIndex (3,5,9),false,(281279/500000)⟩, ⟨areaIndex (3,4,9),false,(275943/500000)⟩,
   ⟨areaIndex (1,3,4),false,(882093/1000000)⟩, ⟨areaIndex (0,3,4),false,(325511/500000)⟩, ⟨areaIndex (0,1,3),false,(30841/50000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[9, 33, 279, 17, 300, 40, 290],⟨areaIndex (0,5,8),true,(106341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[3, 261, 30, 280, 284, 2],⟨areaIndex (3,4,8),true,(26623/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[8, 264, 269, 0, 50, 49, 43],⟨areaIndex (0,2,8),true,(46339/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[9, 265, 270, 1, 23, 48, 42],⟨areaIndex (0,8,9),true,(109511/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[10, 266, 271, 2, 7, 8],⟨areaIndex (2,3,8),false,(11237/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[11, 267, 272, 3, 13, 12],⟨areaIndex (3,8,9),false,(7281/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[0, 264, 270, 271, 54, 3, 301],⟨areaIndex (0,2,7),true,(86699/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[1, 265, 271, 272, 25, 33, 12],⟨areaIndex (1,5,7),true,(235743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, true⟩,[2, 266, 272, 273, 275, 15],⟨areaIndex (3,5,7),false,(6389/20000)⟩⟩, .regular ⟨.polynomial 24,[2, 302, 285],⟨areaIndex (0,2,3),true,(179699/500000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 299, 281],⟨areaIndex (0,2,4),true,(83539/200000)⟩⟩, .regular ⟨.polynomial 46,[46, 300, 9],⟨areaIndex (0,3,4),true,(96179/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(96179/250000)⟩, ⟨areaIndex (0,2,4),true,(83539/200000)⟩, ⟨areaIndex (0,2,3),true,(179699/500000)⟩,
   ⟨areaIndex (3,5,7),false,(6389/20000)⟩, ⟨areaIndex (1,5,7),true,(235743/1000000)⟩, ⟨areaIndex (0,2,7),true,(86699/500000)⟩,
   ⟨areaIndex (3,8,9),false,(7281/15625)⟩, ⟨areaIndex (2,3,8),false,(11237/20000)⟩, ⟨areaIndex (0,8,9),true,(109511/500000)⟩,
   ⟨areaIndex (0,2,8),true,(46339/200000)⟩, ⟨areaIndex (3,4,8),true,(26623/200000)⟩, ⟨areaIndex (0,5,8),true,(106341/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 26,[301, 8, 271],⟨areaIndex (0,4,9),true,(202511/500000)⟩⟩, .regular ⟨.polynomial 53,[294, 5, 40],⟨areaIndex (1,3,5),true,(113217/250000)⟩⟩,
   .regular ⟨.polynomial 27,[290, 286, 15],⟨areaIndex (2,3,4),true,(34841/100000)⟩⟩, .regular ⟨.polynomial 0,[13, 282, 277],⟨areaIndex (3,4,5),true,(63823/200000)⟩⟩,
   .regular ⟨.polynomial 28,[319, 306, 316, 5, 249],⟨areaIndex (0,2,5),true,(155211/1000000)⟩⟩, .regular ⟨.polynomial 29,[39, 307, 317, 5, 250],⟨areaIndex (0,3,5),true,(44597/200000)⟩⟩,
   .regular ⟨.polynomial 30,[318, 5, 317, 308, 251],⟨areaIndex (0,5,9),true,(151359/1000000)⟩⟩, .regular ⟨.polynomial 47,[41, 53, 319, 302, 273],⟨areaIndex (0,1,4),true,(119921/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[39, 294, 304, 5, 277],⟨areaIndex (2,4,9),true,(24909/250000)⟩⟩, .regular ⟨.polynomial 31,[9, 302, 314, 304, 32],⟨areaIndex (3,4,7),true,(162641/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 285, 42, 289, 29],⟨areaIndex (0,3,8),true,(16157/100000)⟩⟩, .regular ⟨.polynomial 33,[3, 7, 313, 306, 33],⟨areaIndex (1,4,5),true,(157921/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(157921/1000000)⟩, ⟨areaIndex (0,3,8),true,(16157/100000)⟩, ⟨areaIndex (3,4,7),true,(162641/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(24909/250000)⟩, ⟨areaIndex (0,1,4),true,(119921/1000000)⟩, ⟨areaIndex (0,5,9),true,(151359/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(44597/200000)⟩, ⟨areaIndex (0,2,5),true,(155211/1000000)⟩, ⟨areaIndex (3,4,5),true,(63823/200000)⟩,
   ⟨areaIndex (2,3,4),true,(34841/100000)⟩, ⟨areaIndex (1,3,5),true,(113217/250000)⟩, ⟨areaIndex (0,4,9),true,(202511/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 49,[307, 284, 303, 2, 26],⟨areaIndex (3,4,8),true,(133151/1000000)⟩⟩, .regular ⟨.polynomial 35,[292, 12, 288, 315, 38, 314, 35],⟨areaIndex (5,8,9),true,(144587/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[48, 298, 307, 15, 319, 45, 29],⟨areaIndex (0,1,7),true,(166437/1000000)⟩⟩, .regular ⟨.polynomial 5,[46, 294, 298, 13, 306, 304, 33],⟨areaIndex (1,2,8),true,(106471/500000)⟩⟩,
   .regular ⟨.polynomial 6,[44, 295, 288, 14, 307, 55, 34],⟨areaIndex (1,7,8),true,(153827/1000000)⟩⟩, .regular ⟨.polynomial 36,[5, 322, 319, 310, 329, 7, 20],⟨areaIndex (0,1,4),true,(60199/500000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 323, 320, 311, 330, 8, 263],⟨areaIndex (3,5,7),true,(12569/100000)⟩⟩, .regular ⟨.polynomial 37,[53, 293, 314, 30, 1, 298, 41],⟨areaIndex (1,5,8),true,(45103/250000)⟩⟩,
   .regular ⟨.polynomial 51,[22, 294, 17, 31, 21, 299, 42],⟨areaIndex (2,5,8),true,(2099/12500)⟩⟩, .regular ⟨.polynomial 38,[23, 291, 10, 33, 30, 297, 28],⟨areaIndex (0,7,9),true,(124751/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[311, 292, 301, 34, 1, 298, 29],⟨areaIndex (5,7,9),true,(112137/1000000)⟩⟩, .regular ⟨.polynomial 8,[8, 328, 316],⟨areaIndex (0,1,3),true,(352437/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(352437/1000000)⟩, ⟨areaIndex (5,7,9),true,(112137/1000000)⟩, ⟨areaIndex (0,7,9),true,(124751/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(2099/12500)⟩, ⟨areaIndex (1,5,8),true,(45103/250000)⟩, ⟨areaIndex (3,5,7),true,(12569/100000)⟩,
   ⟨areaIndex (0,1,4),true,(60199/500000)⟩, ⟨areaIndex (1,7,8),true,(153827/1000000)⟩, ⟨areaIndex (1,2,8),true,(106471/500000)⟩,
   ⟨areaIndex (0,1,7),true,(166437/1000000)⟩, ⟨areaIndex (5,8,9),true,(144587/1000000)⟩, ⟨areaIndex (3,4,8),true,(133151/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 10,[13, 325, 11],⟨areaIndex (0,3,4),true,(387721/1000000)⟩⟩, .regular ⟨.polynomial 40,[330, 3, 301],⟨areaIndex (0,3,9),true,(310751/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[10, 317, 309],⟨areaIndex (1,2,4),true,(199471/500000)⟩⟩, .regular ⟨.polynomial 52,[320, 31, 8],⟨areaIndex (1,3,5),true,(454433/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[321, 11, 305],⟨areaIndex (1,3,8),true,(339827/1000000)⟩⟩, .regular ⟨.polynomial 13,[320, 12, 301],⟨areaIndex (1,4,7),true,(339827/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[313, 9, 304],⟨areaIndex (2,4,5),true,(1106/3125)⟩⟩, .regular ⟨.polynomial 15,[18, 310, 305],⟨areaIndex (3,4,5),true,(319151/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 308, 9],⟨areaIndex (3,5,9),true,(330827/1000000)⟩⟩, .regular ⟨.polynomial 44,[307, 304, 19],⟨areaIndex (4,5,9),true,(330587/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[9],⟨areaIndex (0,1,3),false,(612279/1000000)⟩⟩, .regular ⟨.polynomial 16,[11],⟨areaIndex (0,3,4),false,(647563/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(647563/1000000)⟩, ⟨areaIndex (0,1,3),false,(612279/1000000)⟩, ⟨areaIndex (4,5,9),true,(330587/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(330827/1000000)⟩, ⟨areaIndex (3,4,5),true,(319151/1000000)⟩, ⟨areaIndex (2,4,5),true,(1106/3125)⟩,
   ⟨areaIndex (1,4,7),true,(339827/1000000)⟩, ⟨areaIndex (1,3,8),true,(339827/1000000)⟩, ⟨areaIndex (1,3,5),true,(454433/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(199471/500000)⟩, ⟨areaIndex (0,3,9),true,(310751/1000000)⟩, ⟨areaIndex (0,3,4),true,(387721/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 17,[18],⟨areaIndex (1,3,4),false,(439801/500000)⟩⟩, .regular ⟨.polynomial 18,[3],⟨areaIndex (3,4,9),false,(10991/20000)⟩⟩,
   .regular ⟨.polynomial 19,[6],⟨areaIndex (3,5,9),false,(280493/500000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (3,4,5),false,(54931/100000)⟩⟩,
   .support 45 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [12, 1] ⟨areaIndex (1,5,9),true,(102617/500000)⟩, .regular ⟨.polynomial 20,[9],⟨areaIndex (2,3,5),false,(680849/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[11],⟨areaIndex (2,3,4),false,(2019/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[8, 336, 348, 28, 25, 6],⟨areaIndex (1,4,7),false,(594107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[9, 337, 349, 29, 19, 339],⟨areaIndex (3,4,7),true,(10269/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[8, 0, 15, 338, 341, 331, 36],⟨areaIndex (2,7,9),true,(93701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[9, 33, 337, 17, 358, 40, 348],⟨areaIndex (0,5,8),true,(106743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,3, true⟩,[3, 319, 30, 338, 23, 11, 352],⟨areaIndex (0,3,8),false,(3751/10000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(3751/10000)⟩, ⟨areaIndex (0,5,8),true,(106743/1000000)⟩, ⟨areaIndex (2,7,9),true,(93701/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(10269/62500)⟩, ⟨areaIndex (1,4,7),false,(594107/1000000)⟩, ⟨areaIndex (2,3,4),false,(2019/3125)⟩,
   ⟨areaIndex (2,3,5),false,(680849/1000000)⟩, ⟨areaIndex (1,5,9),true,(102617/500000)⟩, ⟨areaIndex (3,4,5),false,(54931/100000)⟩,
   ⟨areaIndex (3,5,9),false,(280493/500000)⟩, ⟨areaIndex (3,4,9),false,(10991/20000)⟩, ⟨areaIndex (1,3,4),false,(439801/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[4, 320, 31, 339, 343, 3],⟨areaIndex (3,4,8),true,(33589/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[9, 323, 328, 0, 51, 50, 44],⟨areaIndex (0,2,8),true,(234219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[10, 324, 329, 1, 24, 49, 43],⟨areaIndex (0,8,9),true,(22129/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[11, 325, 330, 2, 8, 9],⟨areaIndex (2,3,8),false,(559693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[12, 326, 331, 3, 14, 13],⟨areaIndex (3,8,9),false,(232037/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[0, 323, 329, 330, 55, 3, 360],⟨areaIndex (0,2,7),true,(87343/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[1, 324, 330, 331, 26, 34, 13],⟨areaIndex (1,5,7),true,(240299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, true⟩,[2, 325, 331, 332, 334, 16],⟨areaIndex (3,5,7),false,(317507/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[2, 361, 344],⟨areaIndex (0,2,3),true,(180343/500000)⟩⟩, .regular ⟨.polynomial 25,[7, 358, 340],⟨areaIndex (0,2,4),true,(420219/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[47, 359, 9],⟨areaIndex (0,3,4),true,(194463/500000)⟩⟩, .regular ⟨.polynomial 26,[360, 8, 330],⟨areaIndex (0,4,9),true,(40729/100000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(40729/100000)⟩, ⟨areaIndex (0,3,4),true,(194463/500000)⟩, ⟨areaIndex (0,2,4),true,(420219/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(180343/500000)⟩, ⟨areaIndex (3,5,7),false,(317507/1000000)⟩, ⟨areaIndex (1,5,7),true,(240299/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(87343/500000)⟩, ⟨areaIndex (3,8,9),false,(232037/500000)⟩, ⟨areaIndex (2,3,8),false,(559693/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(22129/100000)⟩, ⟨areaIndex (0,2,8),true,(234219/1000000)⟩, ⟨areaIndex (3,4,8),true,(33589/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 53,[353, 5, 41],⟨areaIndex (1,3,5),true,(458989/1000000)⟩⟩, .regular ⟨.polynomial 27,[349, 345, 16],⟨areaIndex (2,3,4),true,(10947/31250)⟩⟩,
   .regular ⟨.polynomial 0,[13, 341, 336],⟨areaIndex (3,4,5),true,(80089/250000)⟩⟩, .regular ⟨.polynomial 28,[378, 365, 375, 5, 308],⟨areaIndex (0,2,5),true,(77989/500000)⟩⟩,
   .regular ⟨.polynomial 29,[40, 366, 376, 5, 309],⟨areaIndex (0,3,5),true,(56329/250000)⟩⟩, .regular ⟨.polynomial 30,[377, 5, 376, 367, 310],⟨areaIndex (0,5,9),true,(9503/62500)⟩⟩,
   .regular ⟨.polynomial 47,[42, 54, 378, 361, 332],⟨areaIndex (0,1,4),true,(7587/62500)⟩⟩, .regular ⟨.polynomial 48,[40, 353, 363, 5, 336],⟨areaIndex (2,4,9),true,(100403/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 361, 373, 363, 33],⟨areaIndex (3,4,7),true,(164487/1000000)⟩⟩, .regular ⟨.polynomial 32,[4, 344, 43, 348, 30],⟨areaIndex (0,3,8),true,(81787/500000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 7, 372, 365, 34],⟨areaIndex (1,4,5),true,(79861/500000)⟩⟩, .regular ⟨.polynomial 49,[366, 343, 362, 2, 27],⟨areaIndex (3,4,8),true,(26877/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(26877/200000)⟩, ⟨areaIndex (1,4,5),true,(79861/500000)⟩, ⟨areaIndex (0,3,8),true,(81787/500000)⟩,
   ⟨areaIndex (3,4,7),true,(164487/1000000)⟩, ⟨areaIndex (2,4,9),true,(100403/1000000)⟩, ⟨areaIndex (0,1,4),true,(7587/62500)⟩,
   ⟨areaIndex (0,5,9),true,(9503/62500)⟩, ⟨areaIndex (0,3,5),true,(56329/250000)⟩, ⟨areaIndex (0,2,5),true,(77989/500000)⟩,
   ⟨areaIndex (3,4,5),true,(80089/250000)⟩, ⟨areaIndex (2,3,4),true,(10947/31250)⟩, ⟨areaIndex (1,3,5),true,(458989/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 35,[351, 12, 347, 374, 39, 373, 36],⟨areaIndex (5,8,9),true,(146073/1000000)⟩⟩, .regular ⟨.polynomial 50,[49, 357, 366, 15, 378, 46, 30],⟨areaIndex (0,1,7),true,(33729/200000)⟩⟩,
   .regular ⟨.polynomial 5,[47, 353, 357, 13, 365, 363, 34],⟨areaIndex (1,2,8),true,(107837/500000)⟩⟩, .regular ⟨.polynomial 6,[45, 354, 347, 14, 366, 56, 35],⟨areaIndex (1,7,8),true,(156521/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 381, 378, 369, 388, 7, 20],⟨areaIndex (0,1,4),true,(122203/1000000)⟩⟩, .regular ⟨.polynomial 36,[6, 382, 379, 370, 389, 8, 322],⟨areaIndex (3,5,7),true,(63399/500000)⟩⟩,
   .regular ⟨.polynomial 37,[54, 352, 373, 31, 1, 357, 42],⟨areaIndex (1,5,8),true,(182563/1000000)⟩⟩, .regular ⟨.polynomial 51,[22, 353, 17, 32, 21, 358, 43],⟨areaIndex (2,5,8),true,(169893/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[23, 350, 10, 34, 30, 356, 28],⟨areaIndex (0,7,9),true,(25247/200000)⟩⟩, .regular ⟨.polynomial 54,[16, 351, 360, 0, 34, 357, 33],⟨areaIndex (5,7,9),true,(56813/500000)⟩⟩,
   .regular ⟨.polynomial 8,[8, 387, 375],⟨areaIndex (0,1,3),true,(70929/200000)⟩⟩, .regular ⟨.polynomial 10,[13, 384, 11],⟨areaIndex (0,3,4),true,(390959/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(390959/1000000)⟩, ⟨areaIndex (0,1,3),true,(70929/200000)⟩, ⟨areaIndex (5,7,9),true,(56813/500000)⟩,
   ⟨areaIndex (0,7,9),true,(25247/200000)⟩, ⟨areaIndex (2,5,8),true,(169893/1000000)⟩, ⟨areaIndex (1,5,8),true,(182563/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(63399/500000)⟩, ⟨areaIndex (0,1,4),true,(122203/1000000)⟩, ⟨areaIndex (1,7,8),true,(156521/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(107837/500000)⟩, ⟨areaIndex (0,1,7),true,(33729/200000)⟩, ⟨areaIndex (5,8,9),true,(146073/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 40,[389, 3, 360],⟨areaIndex (0,3,9),true,(62447/200000)⟩⟩, .regular ⟨.polynomial 12,[10, 376, 368],⟨areaIndex (1,2,4),true,(200837/500000)⟩⟩,
   .regular ⟨.polynomial 52,[379, 31, 8],⟨areaIndex (1,3,5),true,(460097/1000000)⟩⟩, .regular ⟨.polynomial 41,[380, 11, 364],⟨areaIndex (1,3,8),true,(342521/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[379, 12, 360],⟨areaIndex (1,4,7),true,(342521/1000000)⟩⟩, .regular ⟨.polynomial 14,[372, 9, 363],⟨areaIndex (2,4,5),true,(355893/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[18, 369, 364],⟨areaIndex (3,4,5),true,(64077/200000)⟩⟩, .regular ⟨.polynomial 43,[13, 367, 9],⟨areaIndex (3,5,9),true,(20839/62500)⟩⟩,
   .regular ⟨.polynomial 44,[366, 363, 19],⟨areaIndex (4,5,9),true,(332073/1000000)⟩⟩, .regular ⟨.polynomial 16,[9],⟨areaIndex (0,1,3),false,(609041/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[11],⟨areaIndex (0,3,4),false,(129071/200000)⟩⟩, .regular ⟨.polynomial 17,[18],⟨areaIndex (1,3,4),false,(877797/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(877797/1000000)⟩, ⟨areaIndex (0,3,4),false,(129071/200000)⟩, ⟨areaIndex (0,1,3),false,(609041/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(332073/1000000)⟩, ⟨areaIndex (3,5,9),true,(20839/62500)⟩, ⟨areaIndex (3,4,5),true,(64077/200000)⟩,
   ⟨areaIndex (2,4,5),true,(355893/1000000)⟩, ⟨areaIndex (1,4,7),true,(342521/1000000)⟩, ⟨areaIndex (1,3,8),true,(342521/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(460097/1000000)⟩, ⟨areaIndex (1,2,4),true,(200837/500000)⟩, ⟨areaIndex (0,3,9),true,(62447/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 18,[3],⟨areaIndex (3,4,9),false,(17127/31250)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (3,5,9),false,(69969/125000)⟩⟩,
   .regular ⟨.polynomial 19,[6],⟨areaIndex (3,4,5),false,(546713/1000000)⟩⟩, .support 45 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [12, 1] ⟨areaIndex (1,5,9),true,(208347/1000000)⟩,
   .regular ⟨.polynomial 20,[9],⟨areaIndex (2,3,5),false,(135923/200000)⟩⟩, .regular ⟨.polynomial 21,[11],⟨areaIndex (2,3,4),false,(644107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[8, 395, 407, 28, 25, 6],⟨areaIndex (1,4,7),false,(29553/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[9, 396, 408, 29, 19, 398],⟨areaIndex (3,4,7),true,(20709/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[8, 0, 15, 397, 400, 390, 36],⟨areaIndex (2,7,9),true,(11723/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[9, 33, 396, 17, 417, 40, 407],⟨areaIndex (0,5,8),true,(53509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,3, true⟩,[3, 378, 30, 397, 23, 11, 411],⟨areaIndex (0,3,8),false,(74367/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[4, 379, 31, 398, 402, 3],⟨areaIndex (3,4,8),true,(4227/31250)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(4227/31250)⟩, ⟨areaIndex (0,3,8),false,(74367/200000)⟩, ⟨areaIndex (0,5,8),true,(53509/500000)⟩,
   ⟨areaIndex (2,7,9),true,(11723/125000)⟩, ⟨areaIndex (3,4,7),true,(20709/125000)⟩, ⟨areaIndex (1,4,7),false,(29553/50000)⟩,
   ⟨areaIndex (2,3,4),false,(644107/1000000)⟩, ⟨areaIndex (2,3,5),false,(135923/200000)⟩, ⟨areaIndex (1,5,9),true,(208347/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(546713/1000000)⟩, ⟨areaIndex (3,5,9),false,(69969/125000)⟩, ⟨areaIndex (3,4,9),false,(17127/31250)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[9, 382, 387, 0, 51, 50, 44],⟨areaIndex (0,2,8),true,(235749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[10, 383, 388, 1, 24, 49, 43],⟨areaIndex (0,8,9),true,(44543/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[11, 384, 389, 2, 8, 9],⟨areaIndex (2,3,8),false,(34873/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[12, 385, 390, 3, 14, 13],⟨areaIndex (3,8,9),false,(231273/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[0, 382, 388, 389, 55, 3, 419],⟨areaIndex (0,2,7),true,(87761/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[1, 383, 389, 390, 26, 34, 13],⟨areaIndex (1,5,7),true,(60887/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, true⟩,[2, 384, 390, 391, 393, 16],⟨areaIndex (3,5,7),false,(63193/200000)⟩⟩, .regular ⟨.polynomial 24,[2, 420, 403],⟨areaIndex (0,2,3),true,(180761/500000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 417, 399],⟨areaIndex (0,2,4),true,(421749/1000000)⟩⟩, .regular ⟨.polynomial 46,[47, 418, 9],⟨areaIndex (0,3,4),true,(195919/500000)⟩⟩,
   .regular ⟨.polynomial 26,[419, 8, 389],⟨areaIndex (0,4,9),true,(81743/200000)⟩⟩, .regular ⟨.polynomial 53,[412, 5, 41],⟨areaIndex (1,3,5),true,(231673/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(231673/500000)⟩, ⟨areaIndex (0,4,9),true,(81743/200000)⟩, ⟨areaIndex (0,3,4),true,(195919/500000)⟩,
   ⟨areaIndex (0,2,4),true,(421749/1000000)⟩, ⟨areaIndex (0,2,3),true,(180761/500000)⟩, ⟨areaIndex (3,5,7),false,(63193/200000)⟩,
   ⟨areaIndex (1,5,7),true,(60887/250000)⟩, ⟨areaIndex (0,2,7),true,(87761/500000)⟩, ⟨areaIndex (3,8,9),false,(231273/500000)⟩,
   ⟨areaIndex (2,3,8),false,(34873/62500)⟩, ⟨areaIndex (0,8,9),true,(44543/200000)⟩, ⟨areaIndex (0,2,8),true,(235749/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 27,[408, 404, 16],⟨areaIndex (2,3,4),true,(43959/125000)⟩⟩, .regular ⟨.polynomial 0,[13, 400, 395],⟨areaIndex (3,4,5),true,(20079/62500)⟩⟩,
   .regular ⟨.polynomial 28,[437, 424, 434, 5, 367],⟨areaIndex (0,2,5),true,(156443/1000000)⟩⟩, .regular ⟨.polynomial 29,[40, 425, 435, 5, 368],⟨areaIndex (0,3,5),true,(28359/125000)⟩⟩,
   .regular ⟨.polynomial 30,[436, 5, 435, 426, 369],⟨areaIndex (0,5,9),true,(76241/500000)⟩⟩, .regular ⟨.polynomial 47,[42, 54, 437, 420, 391],⟨areaIndex (0,1,4),true,(122389/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[40, 412, 422, 5, 395],⟨areaIndex (2,4,9),true,(12619/125000)⟩⟩, .regular ⟨.polynomial 31,[9, 420, 432, 422, 33],⟨areaIndex (3,4,7),true,(82903/500000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 403, 43, 407, 30],⟨areaIndex (0,3,8),true,(164957/1000000)⟩⟩, .regular ⟨.polynomial 33,[3, 7, 431, 424, 34],⟨areaIndex (1,4,5),true,(20117/125000)⟩⟩,
   .regular ⟨.polynomial 49,[425, 402, 421, 2, 27],⟨areaIndex (3,4,8),true,(27057/200000)⟩⟩, .regular ⟨.polynomial 35,[410, 12, 406, 433, 39, 432, 36],⟨areaIndex (5,8,9),true,(147153/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(147153/1000000)⟩, ⟨areaIndex (3,4,8),true,(27057/200000)⟩, ⟨areaIndex (1,4,5),true,(20117/125000)⟩,
   ⟨areaIndex (0,3,8),true,(164957/1000000)⟩, ⟨areaIndex (3,4,7),true,(82903/500000)⟩, ⟨areaIndex (2,4,9),true,(12619/125000)⟩,
   ⟨areaIndex (0,1,4),true,(122389/1000000)⟩, ⟨areaIndex (0,5,9),true,(76241/500000)⟩, ⟨areaIndex (0,3,5),true,(28359/125000)⟩,
   ⟨areaIndex (0,2,5),true,(156443/1000000)⟩, ⟨areaIndex (3,4,5),true,(20079/62500)⟩, ⟨areaIndex (2,3,4),true,(43959/125000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 50,[49, 416, 425, 15, 437, 46, 30],⟨areaIndex (0,1,7),true,(10631/62500)⟩⟩, .regular ⟨.polynomial 5,[47, 412, 416, 13, 424, 422, 34],⟨areaIndex (1,2,8),true,(43581/200000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 413, 406, 14, 425, 56, 35],⟨areaIndex (1,7,8),true,(158653/1000000)⟩⟩, .regular ⟨.polynomial 36,[5, 440, 437, 428, 447, 7, 20],⟨areaIndex (0,1,4),true,(24709/200000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 441, 438, 429, 448, 8, 381],⟨areaIndex (3,5,7),true,(7973/62500)⟩⟩, .regular ⟨.polynomial 37,[54, 411, 432, 31, 1, 416, 42],⟨areaIndex (1,5,8),true,(36799/200000)⟩⟩,
   .regular ⟨.polynomial 51,[22, 412, 17, 32, 21, 417, 43],⟨areaIndex (2,5,8),true,(171191/1000000)⟩⟩, .regular ⟨.polynomial 38,[23, 409, 10, 34, 30, 415, 28],⟨areaIndex (0,7,9),true,(127277/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[16, 410, 419, 0, 34, 416, 33],⟨areaIndex (5,7,9),true,(57671/500000)⟩⟩, .regular ⟨.polynomial 8,[8, 446, 434],⟨areaIndex (0,1,3),true,(5564/15625)⟩⟩,
   .regular ⟨.polynomial 10,[13, 443, 11],⟨areaIndex (0,3,4),true,(196621/500000)⟩⟩, .regular ⟨.polynomial 40,[448, 3, 419],⟨areaIndex (0,3,9),true,(313277/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(313277/1000000)⟩, ⟨areaIndex (0,3,4),true,(196621/500000)⟩, ⟨areaIndex (0,1,3),true,(5564/15625)⟩,
   ⟨areaIndex (5,7,9),true,(57671/500000)⟩, ⟨areaIndex (0,7,9),true,(127277/1000000)⟩, ⟨areaIndex (2,5,8),true,(171191/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(36799/200000)⟩, ⟨areaIndex (3,5,7),true,(7973/62500)⟩, ⟨areaIndex (0,1,4),true,(24709/200000)⟩,
   ⟨areaIndex (1,7,8),true,(158653/1000000)⟩, ⟨areaIndex (1,2,8),true,(43581/200000)⟩, ⟨areaIndex (0,1,7),true,(10631/62500)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 12,[10, 435, 427],⟨areaIndex (1,2,4),true,(80781/200000)⟩⟩, .regular ⟨.polynomial 52,[438, 31, 8],⟨areaIndex (1,3,5),true,(116029/250000)⟩⟩,
   .regular ⟨.polynomial 41,[439, 11, 423],⟨areaIndex (1,3,8),true,(344653/1000000)⟩⟩, .regular ⟨.polynomial 13,[438, 12, 419],⟨areaIndex (1,4,7),true,(344653/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[431, 9, 422],⟨areaIndex (2,4,5),true,(357191/1000000)⟩⟩, .regular ⟨.polynomial 15,[18, 428, 423],⟨areaIndex (3,4,5),true,(64257/200000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 426, 9],⟨areaIndex (3,5,9),true,(33591/100000)⟩⟩, .regular ⟨.polynomial 44,[425, 422, 19],⟨areaIndex (4,5,9),true,(333153/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[9],⟨areaIndex (0,1,3),false,(303379/500000)⟩⟩, .regular ⟨.polynomial 16,[11],⟨areaIndex (0,3,4),false,(10061/15625)⟩⟩,
   .regular ⟨.polynomial 17,[18],⟨areaIndex (1,3,4),false,(175291/200000)⟩⟩, .regular ⟨.polynomial 18,[3],⟨areaIndex (3,4,9),false,(68373/125000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(68373/125000)⟩, ⟨areaIndex (1,3,4),false,(175291/200000)⟩, ⟨areaIndex (0,3,4),false,(10061/15625)⟩,
   ⟨areaIndex (0,1,3),false,(303379/500000)⟩, ⟨areaIndex (4,5,9),true,(333153/1000000)⟩, ⟨areaIndex (3,5,9),true,(33591/100000)⟩,
   ⟨areaIndex (3,4,5),true,(64257/200000)⟩, ⟨areaIndex (2,4,5),true,(357191/1000000)⟩, ⟨areaIndex (1,4,7),true,(344653/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(344653/1000000)⟩, ⟨areaIndex (1,3,5),true,(116029/250000)⟩, ⟨areaIndex (1,2,4),true,(80781/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 19,[6],⟨areaIndex (3,5,9),false,(139713/250000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (3,4,5),false,(544227/1000000)⟩⟩,
   .support 45 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [12, 1] ⟨areaIndex (1,5,9),true,(8423/40000)⟩, .regular ⟨.polynomial 20,[9],⟨areaIndex (2,3,5),false,(135743/200000)⟩⟩,
   .regular ⟨.polynomial 21,[11],⟨areaIndex (2,3,4),false,(642809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[8, 454, 466, 28, 25, 6],⟨areaIndex (1,4,7),false,(147211/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[9, 455, 467, 29, 19, 457],⟨areaIndex (3,4,7),true,(33329/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[8, 0, 15, 456, 459, 449, 36],⟨areaIndex (2,7,9),true,(93843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[9, 33, 455, 17, 476, 40, 466],⟨areaIndex (0,5,8),true,(21441/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,3, true⟩,[3, 437, 30, 456, 23, 11, 470],⟨areaIndex (0,3,8),false,(23099/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[4, 438, 31, 457, 461, 3],⟨areaIndex (3,4,8),true,(135927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[9, 441, 446, 0, 51, 50, 44],⟨areaIndex (0,2,8),true,(29603/125000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(29603/125000)⟩, ⟨areaIndex (3,4,8),true,(135927/1000000)⟩, ⟨areaIndex (0,3,8),false,(23099/62500)⟩,
   ⟨areaIndex (0,5,8),true,(21441/200000)⟩, ⟨areaIndex (2,7,9),true,(93843/1000000)⟩, ⟨areaIndex (3,4,7),true,(33329/200000)⟩,
   ⟨areaIndex (1,4,7),false,(147211/250000)⟩, ⟨areaIndex (2,3,4),false,(642809/1000000)⟩, ⟨areaIndex (2,3,5),false,(135743/200000)⟩,
   ⟨areaIndex (1,5,9),true,(8423/40000)⟩, ⟨areaIndex (3,4,5),false,(544227/1000000)⟩, ⟨areaIndex (3,5,9),false,(139713/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[10, 442, 447, 1, 24, 49, 43],⟨areaIndex (0,8,9),true,(44749/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[11, 443, 448, 2, 8, 9],⟨areaIndex (2,3,8),false,(278299/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[12, 444, 449, 3, 14, 13],⟨areaIndex (3,8,9),false,(18453/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[0, 441, 447, 448, 55, 3, 478],⟨areaIndex (0,2,7),true,(88063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[1, 442, 448, 449, 26, 34, 13],⟨areaIndex (1,5,7),true,(245823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, true⟩,[2, 443, 449, 450, 452, 16],⟨areaIndex (3,5,7),false,(314783/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[2, 479, 462],⟨areaIndex (0,2,3),true,(181063/500000)⟩⟩, .regular ⟨.polynomial 25,[7, 476, 458],⟨areaIndex (0,2,4),true,(52853/125000)⟩⟩,
   .regular ⟨.polynomial 46,[47, 477, 9],⟨areaIndex (0,3,4),true,(98471/250000)⟩⟩, .regular ⟨.polynomial 26,[478, 8, 448],⟨areaIndex (0,4,9),true,(81949/200000)⟩⟩,
   .regular ⟨.polynomial 53,[471, 5, 41],⟨areaIndex (1,3,5),true,(466391/1000000)⟩⟩, .regular ⟨.polynomial 27,[467, 463, 16],⟨areaIndex (2,3,4),true,(70529/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(70529/200000)⟩, ⟨areaIndex (1,3,5),true,(466391/1000000)⟩, ⟨areaIndex (0,4,9),true,(81949/200000)⟩,
   ⟨areaIndex (0,3,4),true,(98471/250000)⟩, ⟨areaIndex (0,2,4),true,(52853/125000)⟩, ⟨areaIndex (0,2,3),true,(181063/500000)⟩,
   ⟨areaIndex (3,5,7),false,(314783/1000000)⟩, ⟨areaIndex (1,5,7),true,(245823/1000000)⟩, ⟨areaIndex (0,2,7),true,(88063/500000)⟩,
   ⟨areaIndex (3,8,9),false,(18453/40000)⟩, ⟨areaIndex (2,3,8),false,(278299/500000)⟩, ⟨areaIndex (0,8,9),true,(44749/200000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 0,[13, 459, 454],⟨areaIndex (3,4,5),true,(321927/1000000)⟩⟩, .regular ⟨.polynomial 28,[496, 483, 493, 5, 426],⟨areaIndex (0,2,5),true,(15677/100000)⟩⟩,
   .regular ⟨.polynomial 29,[40, 484, 494, 5, 427],⟨areaIndex (0,3,5),true,(45587/200000)⟩⟩, .regular ⟨.polynomial 48,[38, 469, 479, 3, 452],⟨areaIndex (2,4,9),true,(50691/500000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 477, 489, 479, 31],⟨areaIndex (3,4,7),true,(166743/1000000)⟩⟩, .regular ⟨.polynomial 32,[2, 460, 41, 464, 28],⟨areaIndex (0,3,8),true,(82963/500000)⟩⟩,
   .regular ⟨.polynomial 33,[50, 5, 488, 481, 32],⟨areaIndex (1,4,5),true,(162003/1000000)⟩⟩, .regular ⟨.polynomial 49,[482, 459, 478, 2, 25],⟨areaIndex (3,4,8),true,(67971/500000)⟩⟩,
   .regular ⟨.polynomial 35,[467, 10, 463, 490, 37, 489, 34],⟨areaIndex (5,8,9),true,(18499/125000)⟩⟩, .regular ⟨.polynomial 50,[47, 473, 482, 13, 494, 44, 28],⟨areaIndex (0,1,7),true,(21391/125000)⟩⟩,
   .regular ⟨.polynomial 5,[45, 469, 473, 11, 481, 479, 32],⟨areaIndex (1,2,8),true,(109901/500000)⟩⟩, .regular ⟨.polynomial 6,[43, 470, 463, 12, 482, 54, 33],⟨areaIndex (1,7,8),true,(80197/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(80197/500000)⟩, ⟨areaIndex (1,2,8),true,(109901/500000)⟩, ⟨areaIndex (0,1,7),true,(21391/125000)⟩,
   ⟨areaIndex (5,8,9),true,(18499/125000)⟩, ⟨areaIndex (3,4,8),true,(67971/500000)⟩, ⟨areaIndex (1,4,5),true,(162003/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(82963/500000)⟩, ⟨areaIndex (3,4,7),true,(166743/1000000)⟩, ⟨areaIndex (2,4,9),true,(50691/500000)⟩,
   ⟨areaIndex (0,3,5),true,(45587/200000)⟩, ⟨areaIndex (0,2,5),true,(15677/100000)⟩, ⟨areaIndex (3,4,5),true,(321927/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 36,[5, 497, 494, 485, 504, 7, 18],⟨areaIndex (0,1,4),true,(124601/1000000)⟩⟩, .regular ⟨.polynomial 36,[6, 498, 495, 486, 505, 8, 438],⟨areaIndex (3,5,7),true,(128177/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[52, 468, 489, 29, 1, 473, 40],⟨areaIndex (1,5,8),true,(184973/1000000)⟩⟩, .regular ⟨.polynomial 51,[20, 469, 15, 30, 19, 474, 41],⟨areaIndex (2,5,8),true,(43021/250000)⟩⟩,
   .regular ⟨.polynomial 38,[21, 466, 10, 32, 28, 472, 26],⟨areaIndex (0,7,9),true,(128051/1000000)⟩⟩, .regular ⟨.polynomial 54,[14, 467, 476, 0, 32, 473, 31],⟨areaIndex (5,7,9),true,(58277/500000)⟩⟩,
   .regular ⟨.polynomial 8,[8, 503, 491],⟨areaIndex (0,1,3),true,(44641/125000)⟩⟩, .regular ⟨.polynomial 10,[13, 500, 11],⟨areaIndex (0,3,4),true,(98717/250000)⟩⟩,
   .regular ⟨.polynomial 40,[505, 3, 476],⟨areaIndex (0,3,9),true,(314051/1000000)⟩⟩, .regular ⟨.polynomial 12,[10, 492, 484],⟨areaIndex (1,2,4),true,(202901/500000)⟩⟩,
   .regular ⟨.polynomial 52,[495, 29, 8],⟨areaIndex (1,3,5),true,(467/1000)⟩⟩, .regular ⟨.polynomial 41,[496, 11, 480],⟨areaIndex (1,3,8),true,(173197/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(173197/500000)⟩, ⟨areaIndex (1,3,5),true,(467/1000)⟩, ⟨areaIndex (1,2,4),true,(202901/500000)⟩,
   ⟨areaIndex (0,3,9),true,(314051/1000000)⟩, ⟨areaIndex (0,3,4),true,(98717/250000)⟩, ⟨areaIndex (0,1,3),true,(44641/125000)⟩,
   ⟨areaIndex (5,7,9),true,(58277/500000)⟩, ⟨areaIndex (0,7,9),true,(128051/1000000)⟩, ⟨areaIndex (2,5,8),true,(43021/250000)⟩,
   ⟨areaIndex (1,5,8),true,(184973/1000000)⟩, ⟨areaIndex (3,5,7),true,(128177/1000000)⟩, ⟨areaIndex (0,1,4),true,(124601/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 13,[495, 12, 476],⟨areaIndex (1,4,7),true,(173197/500000)⟩⟩, .regular ⟨.polynomial 14,[488, 9, 479],⟨areaIndex (2,4,5),true,(89521/250000)⟩⟩,
   .regular ⟨.polynomial 15,[18, 485, 480],⟨areaIndex (3,4,5),true,(160971/500000)⟩⟩, .regular ⟨.polynomial 43,[13, 483, 9],⟨areaIndex (3,5,9),true,(337731/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[482, 479, 19],⟨areaIndex (4,5,9),true,(41749/125000)⟩⟩, .regular ⟨.polynomial 16,[9],⟨areaIndex (0,1,3),false,(151283/250000)⟩⟩,
   .regular ⟨.polynomial 16,[11],⟨areaIndex (0,3,4),false,(80359/125000)⟩⟩, .regular ⟨.polynomial 17,[18],⟨areaIndex (1,3,4),false,(875399/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[3],⟨areaIndex (3,4,9),false,(109229/200000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (3,5,9),false,(111639/200000)⟩⟩,
   .regular ⟨.polynomial 19,[6],⟨areaIndex (3,4,5),false,(271203/500000)⟩⟩, .support 55 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [14, 5] ⟨areaIndex (1,3,9),true,(128281/1000000)⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(128281/1000000)⟩, ⟨areaIndex (3,4,5),false,(271203/500000)⟩, ⟨areaIndex (3,5,9),false,(111639/200000)⟩,
   ⟨areaIndex (3,4,9),false,(109229/200000)⟩, ⟨areaIndex (1,3,4),false,(875399/1000000)⟩, ⟨areaIndex (0,3,4),false,(80359/125000)⟩,
   ⟨areaIndex (0,1,3),false,(151283/250000)⟩, ⟨areaIndex (4,5,9),true,(41749/125000)⟩, ⟨areaIndex (3,5,9),true,(337731/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(160971/500000)⟩, ⟨areaIndex (2,4,5),true,(89521/250000)⟩, ⟨areaIndex (1,4,7),true,(173197/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.support 45 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [13, 2] ⟨areaIndex (1,5,9),true,(212183/1000000)⟩, .regular ⟨.polynomial 20,[10],⟨areaIndex (2,3,5),false,(339029/500000)⟩⟩,
   .regular ⟨.polynomial 21,[12],⟨areaIndex (2,3,4),false,(160479/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[9, 512, 524, 29, 26, 7],⟨areaIndex (1,4,7),false,(293589/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[10, 513, 525, 30, 20, 515],⟨areaIndex (3,4,7),true,(167343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[9, 0, 16, 514, 517, 507, 37],⟨areaIndex (2,7,9),true,(9389/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[2, 494, 30, 513, 2],⟨areaIndex (1,7,8),false,(200589/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[3, 495, 31, 514, 518, 2],⟨areaIndex (3,4,8),true,(136423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[9, 498, 503, 0, 49, 48, 42],⟨areaIndex (0,2,8),true,(237597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[10, 499, 504, 1, 6, 7],⟨areaIndex (2,3,8),false,(555603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[11, 500, 505, 2, 13, 12],⟨areaIndex (3,8,9),false,(230211/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[0, 497, 503, 504, 52, 2, 534],⟨areaIndex (0,2,7),true,(176567/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(176567/1000000)⟩, ⟨areaIndex (3,8,9),false,(230211/500000)⟩, ⟨areaIndex (2,3,8),false,(555603/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(237597/1000000)⟩, ⟨areaIndex (3,4,8),true,(136423/1000000)⟩, ⟨areaIndex (1,7,8),false,(200589/500000)⟩,
   ⟨areaIndex (2,7,9),true,(9389/100000)⟩, ⟨areaIndex (3,4,7),true,(167343/1000000)⟩, ⟨areaIndex (1,4,7),false,(293589/500000)⟩,
   ⟨areaIndex (2,3,4),false,(160479/250000)⟩, ⟨areaIndex (2,3,5),false,(339029/500000)⟩, ⟨areaIndex (1,5,9),true,(212183/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[1, 498, 504, 505, 25, 33, 11],⟨areaIndex (1,5,7),true,(49487/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, true⟩,[2, 499, 505, 506, 508, 15],⟨areaIndex (3,5,7),false,(39239/125000)⟩⟩,
   .regular ⟨.polynomial 24,[2, 535, 518],⟨areaIndex (0,2,3),true,(362567/1000000)⟩⟩, .regular ⟨.polynomial 25,[6, 532, 514],⟨areaIndex (0,2,4),true,(423597/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[46, 533, 8],⟨areaIndex (0,3,4),true,(395349/1000000)⟩⟩, .regular ⟨.polynomial 53,[526, 4, 39],⟨areaIndex (1,3,5),true,(117153/250000)⟩⟩,
   .regular ⟨.polynomial 0,[10, 513, 508],⟨areaIndex (3,4,5),true,(322423/1000000)⟩⟩, .regular ⟨.polynomial 28,[550, 537, 547, 3, 480],⟨areaIndex (0,2,5),true,(39251/250000)⟩⟩,
   .regular ⟨.polynomial 29,[37, 538, 548, 3, 481],⟨areaIndex (0,3,5),true,(228693/1000000)⟩⟩, .regular ⟨.polynomial 56,[35, 21, 533, 532, 502],⟨areaIndex (1,2,3),true,(130379/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 531, 543, 533, 28],⟨areaIndex (3,4,7),true,(167417/1000000)⟩⟩, .regular ⟨.polynomial 32,[2, 514, 38, 518, 25],⟨areaIndex (0,3,8),true,(16663/100000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(16663/100000)⟩, ⟨areaIndex (3,4,7),true,(167417/1000000)⟩, ⟨areaIndex (1,2,3),true,(130379/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(228693/1000000)⟩, ⟨areaIndex (0,2,5),true,(39251/250000)⟩, ⟨areaIndex (3,4,5),true,(322423/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(117153/250000)⟩, ⟨areaIndex (0,3,4),true,(395349/1000000)⟩, ⟨areaIndex (0,2,4),true,(423597/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(362567/1000000)⟩, ⟨areaIndex (3,5,7),false,(39239/125000)⟩, ⟨areaIndex (1,5,7),true,(49487/200000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 33,[47, 5, 542, 535, 29],⟨areaIndex (1,4,5),true,(20361/125000)⟩⟩, .regular ⟨.polynomial 49,[536, 513, 532, 2, 21],⟨areaIndex (3,4,8),true,(27287/200000)⟩⟩,
   .regular ⟨.polynomial 50,[43, 526, 535, 10, 547, 40, 23],⟨areaIndex (0,1,7),true,(85951/500000)⟩⟩, .regular ⟨.polynomial 5,[41, 522, 526, 9, 534, 532, 28],⟨areaIndex (1,2,8),true,(110623/500000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 523, 516, 10, 535, 50, 29],⟨areaIndex (1,7,8),true,(40429/250000)⟩⟩, .regular ⟨.polynomial 36,[4, 550, 547, 538, 557, 6, 15],⟨areaIndex (0,1,4),true,(3919/31250)⟩⟩,
   .regular ⟨.polynomial 38,[15, 516, 6, 24, 21, 522, 20],⟨areaIndex (0,7,9),true,(128617/1000000)⟩⟩, .regular ⟨.polynomial 57,[9, 517, 43, 25, 3, 523, 21],⟨areaIndex (1,7,9),true,(117393/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 549, 6],⟨areaIndex (0,3,4),true,(79213/200000)⟩⟩, .regular ⟨.polynomial 40,[554, 2, 525],⟨areaIndex (0,3,9),true,(314617/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 541, 533],⟨areaIndex (1,2,4),true,(203623/500000)⟩⟩, .regular ⟨.polynomial 41,[544, 6, 528],⟨areaIndex (1,3,8),true,(86929/250000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(86929/250000)⟩, ⟨areaIndex (1,2,4),true,(203623/500000)⟩, ⟨areaIndex (0,3,9),true,(314617/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(79213/200000)⟩, ⟨areaIndex (1,7,9),true,(117393/1000000)⟩, ⟨areaIndex (0,7,9),true,(128617/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(3919/31250)⟩, ⟨areaIndex (1,7,8),true,(40429/250000)⟩, ⟨areaIndex (1,2,8),true,(110623/500000)⟩,
   ⟨areaIndex (0,1,7),true,(85951/500000)⟩, ⟨areaIndex (3,4,8),true,(27287/200000)⟩, ⟨areaIndex (1,4,5),true,(20361/125000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 13,[543, 7, 524],⟨areaIndex (1,4,7),true,(86929/250000)⟩⟩, .regular ⟨.polynomial 16,[4],⟨areaIndex (0,1,3),false,(120787/200000)⟩⟩,
   .regular ⟨.polynomial 17,[8],⟨areaIndex (1,3,4),false,(27331/31250)⟩⟩, .support 58 ⟨areaIndex (1,2,8), areaIndex (1,7,8), areaIndex (1,2,7), (1023/1000)⟩ [11, 32] ⟨areaIndex (1,2,7),true,(67241/500000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[2, 549, 561, 13, 7, 551],⟨areaIndex (3,4,7),true,(167859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[2, 15, 548, 5, 569, 20, 559],⟨areaIndex (0,5,8),true,(26857/250000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(26857/250000)⟩, ⟨areaIndex (3,4,7),true,(167859/1000000)⟩, ⟨areaIndex (1,2,7),true,(67241/500000)⟩,
   ⟨areaIndex (1,3,4),false,(27331/31250)⟩, ⟨areaIndex (0,1,3),false,(120787/200000)⟩, ⟨areaIndex (1,4,7),true,(86929/250000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(39251/250000)⟩, ⟨areaIndex (0,3,5),true,(228693/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(314617/1000000)⟩, ⟨areaIndex (0,5,8),true,(26857/250000)⟩, ⟨areaIndex (1,2,4),true,(203623/500000)⟩,
   ⟨areaIndex (1,2,7),true,(67241/500000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,4,7),true,(86929/250000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(117393/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(167859/1000000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩]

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
  have hsub : exported.all (state43.contains) = true := by decide +kernel
  intro e he
  exact hb44 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmpmpmmStage0
