module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_FH/rmpmpmpmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmpmpmpmStage0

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
   Bracket.fact (4,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(60338656293/500000000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (173907727/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (60338656293/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .six 0 9 3 4 5 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .six 2 3 4 5 7 9

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 3 5 0 1 4 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 4 7 1 3 5 9

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .affine (0,1,4,8)

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (0,4,8,9)

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (1,3,4,7)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (1,4,5,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (3,5,7,9)

def clause10 : Clause := [(relation10.index facts false).getD []]

def terms11 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[(1,3,4),(3,4,9)]), ((-1023/1000),[(1,3,4)]), ((-1023/1000),[(1,4,9)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms16 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-1023/1000),[(1,3,5)]), ((-1023/1000),[(1,5,9)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation18 : Relation := .fan (0,1,3) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (0,1,4) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (0,4,7) 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .fan (0,4,9) 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .fan (1,3,8) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (1,4,5) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (3,8,9) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (4,5,7) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 0 4 1 3 5 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 0 4 3 5 8 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 1 3 0 4 7 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 3 8 0 4 5 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 4 7 2 3 5 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 7 9 1 3 4 5

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,3,4,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,3,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,3,4,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (4,5,8,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def terms36 : SignedPoly := [((1),[(1,3,8),(3,8,9)]), ((-1023/1000),[(1,3,8)]), ((-1023/1000),[(1,8,9)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms37 : SignedPoly := [((1),[(3,8,9),(1,3,8)]), ((-1023/1000),[(3,8,9)]), ((-1023/1000),[(1,3,9)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation38 : Relation := .fan (1,3,5) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 1 3 4 5 7 9

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 4 9 0 3 5 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨1,0,2,4,7⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨9,2,4,5,7⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 3 5 2 4 7 9

def clause45 : Clause := [(relation45.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   clause11_holds S hbox hs,
   clause12_holds S hbox hs,
   clause13_holds S hbox hs,
   clause14_holds S hbox hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[32, 7, 28, 11, 1],⟨areaIndex (1,5,8),true,(13833/125000)⟩⟩, .regular ⟨.polynomial 1,[24, 8, 21, 12, 2],⟨areaIndex (2,5,8),true,(13833/125000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 46, 13, 42, 16, 39, 3],⟨areaIndex (0,8,9),true,(103663/1000000)⟩⟩, .regular ⟨.polynomial 3,[11, 24, 7, 26, 9, 25, 5],⟨areaIndex (5,7,9),true,(13021/125000)⟩⟩,
   .regular ⟨.polynomial 4,[56, 15, 31, 50, 45, 36, 5],⟨areaIndex (0,1,8),true,(125473/1000000)⟩⟩, .regular ⟨.polynomial 5,[37, 9, 31, 20, 34, 13, 5],⟨areaIndex (1,4,7),true,(3727/40000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 47, 33],⟨areaIndex (0,1,4),true,(311473/1000000)⟩⟩, .regular ⟨.polynomial 7,[48, 4, 10],⟨areaIndex (0,4,9),true,(289663/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[39, 2, 23],⟨areaIndex (1,3,4),true,(11167/40000)⟩⟩, .regular ⟨.polynomial 9,[36, 8, 16],⟨areaIndex (1,4,5),true,(37083/125000)⟩⟩,
   .regular ⟨.polynomial 10,[22, 19, 6],⟨areaIndex (3,5,9),true,(36271/125000)⟩⟩, .regular ⟨.polynomial 11,[58],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (3,5,9),true,(36271/125000)⟩, ⟨areaIndex (1,4,5),true,(37083/125000)⟩,
   ⟨areaIndex (1,3,4),true,(11167/40000)⟩, ⟨areaIndex (0,4,9),true,(289663/1000000)⟩, ⟨areaIndex (0,1,4),true,(311473/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(3727/40000)⟩, ⟨areaIndex (0,1,8),true,(125473/1000000)⟩, ⟨areaIndex (5,7,9),true,(13021/125000)⟩,
   ⟨areaIndex (0,8,9),true,(103663/1000000)⟩, ⟨areaIndex (2,5,8),true,(13833/125000)⟩, ⟨areaIndex (1,5,8),true,(13833/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[65],⟨areaIndex (0,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 12,[4],⟨areaIndex (0,1,4),false,(28833/40000)⟩⟩,
   .regular ⟨.polynomial 12,[7],⟨areaIndex (1,3,4),false,(688527/1000000)⟩⟩, .regular ⟨.polynomial 13,[21],⟨areaIndex (3,4,9),false,(601137/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[29],⟨areaIndex (4,5,9),false,(601137/1000000)⟩⟩, .regular ⟨.polynomial 14,[33],⟨areaIndex (3,5,9),false,(601137/1000000)⟩⟩,
   .support 15 ⟨areaIndex (1,3,4), areaIndex (3,4,9), areaIndex (1,4,9), (1023/1000)⟩ [9, 2] ⟨areaIndex (1,4,9),true,(921/8000)⟩, .support 16 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [51, 1] ⟨areaIndex (1,5,9),true,(85767/500000)⟩,
   .regular ⟨.polynomial 17,[44],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[9, 52, 66, 71, 59, 20, 32],⟨areaIndex (5,7,8),true,(47639/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[8, 49, 63, 17, 10, 7],⟨areaIndex (1,3,8),false,(24893/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[2, 30, 21, 42, 40, 27, 19],⟨areaIndex (7,8,9),true,(2361/25000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(2361/25000)⟩, ⟨areaIndex (1,3,8),false,(24893/40000)⟩, ⟨areaIndex (5,7,8),true,(47639/500000)⟩,
   ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (1,5,9),true,(85767/500000)⟩, ⟨areaIndex (1,4,9),true,(921/8000)⟩,
   ⟨areaIndex (3,5,9),false,(601137/1000000)⟩, ⟨areaIndex (4,5,9),false,(601137/1000000)⟩, ⟨areaIndex (3,4,9),false,(601137/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(688527/1000000)⟩, ⟨areaIndex (0,1,4),false,(28833/40000)⟩, ⟨areaIndex (0,3,4),false,(721/1000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[25, 31, 35, 38, 77, 17, 75],⟨areaIndex (0,1,8),true,(157407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[26, 32, 36, 39, 70, 67, 64],⟨areaIndex (0,7,8),true,(61309/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[27, 33, 37, 40, 70, 18, 63],⟨areaIndex (0,8,9),true,(76967/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[28, 34, 38, 41, 59, 17],⟨areaIndex (1,5,8),true,(28369/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[29, 35, 39, 42, 57, 9, 8],⟨areaIndex (1,8,9),true,(27257/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[30, 36, 40, 43, 13, 11],⟨areaIndex (3,8,9),false,(252707/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,1, false⟩,[14, 34, 39, 45, 83, 23, 79],⟨areaIndex (0,1,7),true,(77787/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[15, 35, 40, 46, 61, 58, 2],⟨areaIndex (1,7,8),true,(24851/200000)⟩⟩,
   .regular ⟨.polynomial 18,[1, 77, 63],⟨areaIndex (0,1,3),true,(170787/500000)⟩⟩, .regular ⟨.polynomial 19,[8, 74, 60],⟨areaIndex (0,1,4),true,(343407/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[75, 8, 39],⟨areaIndex (0,4,7),true,(154309/500000)⟩⟩, .regular ⟨.polynomial 21,[76, 8, 38],⟨areaIndex (0,4,9),true,(169967/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(169967/500000)⟩, ⟨areaIndex (0,4,7),true,(154309/500000)⟩, ⟨areaIndex (0,1,4),true,(343407/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(170787/500000)⟩, ⟨areaIndex (1,7,8),true,(24851/200000)⟩, ⟨areaIndex (0,1,7),true,(77787/500000)⟩,
   ⟨areaIndex (3,8,9),false,(252707/500000)⟩, ⟨areaIndex (1,8,9),true,(27257/250000)⟩, ⟨areaIndex (1,5,8),true,(28369/250000)⟩,
   ⟨areaIndex (0,8,9),true,(76967/500000)⟩, ⟨areaIndex (0,7,8),true,(61309/500000)⟩, ⟨areaIndex (0,1,8),true,(157407/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 22,[67, 4, 46],⟨areaIndex (1,3,8),true,(62051/200000)⟩⟩, .regular ⟨.polynomial 23,[64, 9, 44],⟨areaIndex (1,4,5),true,(74869/250000)⟩⟩,
   .regular ⟨.polynomial 24,[48, 47, 14],⟨areaIndex (3,8,9),true,(7011/25000)⟩⟩, .regular ⟨.polynomial 25,[46, 44, 17],⟨areaIndex (4,5,7),true,(140639/500000)⟩⟩,
   .regular ⟨.polynomial 26,[72, 81, 51, 6, 3, 83, 27],⟨areaIndex (1,5,8),true,(8623/62500)⟩⟩, .regular ⟨.polynomial 27,[52, 5, 2, 84, 30, 82, 28],⟨areaIndex (5,8,9),true,(14681/125000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 71, 46, 9, 6, 73, 27],⟨areaIndex (0,7,9),true,(133737/1000000)⟩⟩, .regular ⟨.polynomial 29,[86, 4, 80, 57, 7, 54, 26],⟨areaIndex (0,3,8),true,(110363/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[76, 48, 24, 59, 73, 4, 26],⟨areaIndex (1,4,7),true,(26881/200000)⟩⟩, .regular ⟨.polynomial 30,[68, 49, 63, 60, 66, 5, 27],⟨areaIndex (2,4,7),true,(24451/200000)⟩⟩,
   .regular ⟨.polynomial 31,[62, 71, 8, 55, 78, 50, 31],⟨areaIndex (5,7,9),true,(1679/12500)⟩⟩, .regular ⟨.polynomial 32,[3, 88, 61],⟨areaIndex (0,3,4),true,(296363/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(296363/1000000)⟩, ⟨areaIndex (5,7,9),true,(1679/12500)⟩, ⟨areaIndex (2,4,7),true,(24451/200000)⟩,
   ⟨areaIndex (1,4,7),true,(26881/200000)⟩, ⟨areaIndex (0,3,8),true,(110363/1000000)⟩, ⟨areaIndex (0,7,9),true,(133737/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(14681/125000)⟩, ⟨areaIndex (1,5,8),true,(8623/62500)⟩, ⟨areaIndex (4,5,7),true,(140639/500000)⟩,
   ⟨areaIndex (3,8,9),true,(7011/25000)⟩, ⟨areaIndex (1,4,5),true,(74869/250000)⟩, ⟨areaIndex (1,3,8),true,(62051/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 33,[93, 5, 57],⟨areaIndex (0,3,9),true,(319737/1000000)⟩⟩, .regular ⟨.polynomial 8,[80, 4, 64],⟨areaIndex (1,3,4),true,(64081/200000)⟩⟩,
   .regular ⟨.polynomial 9,[77, 9, 57],⟨areaIndex (1,4,5),true,(5062/15625)⟩⟩, .regular ⟨.polynomial 34,[73, 5, 66],⟨areaIndex (2,3,4),true,(61651/200000)⟩⟩,
   .regular ⟨.polynomial 10,[64, 61, 5],⟨areaIndex (3,5,9),true,(1001/3125)⟩⟩, .regular ⟨.polynomial 35,[60, 56, 11],⟨areaIndex (4,5,9),true,(37931/125000)⟩⟩,
   .regular ⟨.polynomial 11,[6],⟨areaIndex (0,1,3),false,(703637/1000000)⟩⟩, .regular ⟨.polynomial 11,[22],⟨areaIndex (0,3,4),false,(329213/500000)⟩⟩,
   .regular ⟨.polynomial 12,[6],⟨areaIndex (0,1,4),false,(135919/200000)⟩⟩, .regular ⟨.polynomial 12,[23],⟨areaIndex (1,3,4),false,(656593/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[4],⟨areaIndex (3,4,9),false,(576689/1000000)⟩⟩, .regular ⟨.polynomial 14,[6],⟨areaIndex (3,4,5),false,(559817/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(559817/1000000)⟩, ⟨areaIndex (3,4,9),false,(576689/1000000)⟩, ⟨areaIndex (1,3,4),false,(656593/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(135919/200000)⟩, ⟨areaIndex (0,3,4),false,(329213/500000)⟩, ⟨areaIndex (0,1,3),false,(703637/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(37931/125000)⟩, ⟨areaIndex (3,5,9),true,(1001/3125)⟩, ⟨areaIndex (2,3,4),true,(61651/200000)⟩,
   ⟨areaIndex (1,4,5),true,(5062/15625)⟩, ⟨areaIndex (1,3,4),true,(64081/200000)⟩, ⟨areaIndex (0,3,9),true,(319737/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.support 36 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [23, 30] ⟨areaIndex (1,8,9),true,(156973/1000000)⟩, .support 37 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [22, 38] ⟨areaIndex (1,3,9),true,(109839/1000000)⟩,
   .regular ⟨.polynomial 17,[10],⟨areaIndex (2,4,5),false,(138349/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[8, 94, 108, 32, 101, 22, 74],⟨areaIndex (5,7,8),true,(98943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[7, 91, 105, 39, 112, 99, 1],⟨areaIndex (2,5,8),false,(476967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[8, 92, 106, 40, 22, 90, 69],⟨areaIndex (7,8,9),true,(49287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[10, 80, 107, 22, 11, 8],⟨areaIndex (1,3,8),false,(298183/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[7, 74, 78, 81, 34, 33, 118],⟨areaIndex (0,1,8),true,(175893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[8, 75, 79, 82, 113, 33, 107],⟨areaIndex (0,7,8),true,(128819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[9, 76, 80, 83, 20, 33, 106],⟨areaIndex (0,8,9),true,(21461/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[10, 77, 81, 84, 11, 52],⟨areaIndex (3,8,9),false,(124303/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,1, false⟩,[12, 75, 80, 86, 38, 37, 120],⟨areaIndex (0,1,7),true,(43367/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(43367/250000)⟩, ⟨areaIndex (3,8,9),false,(124303/250000)⟩, ⟨areaIndex (0,8,9),true,(21461/125000)⟩,
   ⟨areaIndex (0,7,8),true,(128819/1000000)⟩, ⟨areaIndex (0,1,8),true,(175893/1000000)⟩, ⟨areaIndex (1,3,8),false,(298183/500000)⟩,
   ⟨areaIndex (7,8,9),true,(49287/500000)⟩, ⟨areaIndex (2,5,8),false,(476967/1000000)⟩, ⟨areaIndex (5,7,8),true,(98943/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(138349/200000)⟩, ⟨areaIndex (1,3,9),true,(109839/1000000)⟩, ⟨areaIndex (1,8,9),true,(156973/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[13, 76, 81, 87, 104, 21, 52],⟨areaIndex (1,5,7),true,(117767/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[14, 77, 82, 88, 36, 100, 12],⟨areaIndex (1,7,8),true,(8647/62500)⟩⟩,
   .regular ⟨.polynomial 18,[2, 119, 105],⟨areaIndex (0,1,3),true,(89867/250000)⟩⟩, .regular ⟨.polynomial 19,[7, 116, 102],⟨areaIndex (0,1,4),true,(361893/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[117, 7, 81],⟨areaIndex (0,4,7),true,(314819/1000000)⟩⟩, .regular ⟨.polynomial 21,[118, 7, 80],⟨areaIndex (0,4,9),true,(44711/125000)⟩⟩,
   .regular ⟨.polynomial 38,[109, 5, 90],⟨areaIndex (1,3,5),true,(210767/500000)⟩⟩, .regular ⟨.polynomial 22,[110, 5, 89],⟨areaIndex (1,3,8),true,(5068/15625)⟩⟩,
   .regular ⟨.polynomial 24,[90, 89, 14],⟨areaIndex (3,8,9),true,(142287/500000)⟩⟩, .regular ⟨.polynomial 25,[88, 86, 17],⟨areaIndex (4,5,7),true,(284943/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[130, 93, 120, 105, 17],⟨areaIndex (0,3,5),true,(99239/1000000)⟩⟩, .regular ⟨.polynomial 26,[4, 124, 94, 7, 3, 126, 27],⟨areaIndex (1,5,8),true,(156469/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(156469/1000000)⟩, ⟨areaIndex (0,3,5),true,(99239/1000000)⟩, ⟨areaIndex (4,5,7),true,(284943/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(142287/500000)⟩, ⟨areaIndex (1,3,8),true,(5068/15625)⟩, ⟨areaIndex (1,3,5),true,(210767/500000)⟩,
   ⟨areaIndex (0,4,9),true,(44711/125000)⟩, ⟨areaIndex (0,4,7),true,(314819/1000000)⟩, ⟨areaIndex (0,1,4),true,(361893/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(89867/250000)⟩, ⟨areaIndex (1,7,8),true,(8647/62500)⟩, ⟨areaIndex (1,5,7),true,(117767/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 27,[95, 6, 3, 127, 31, 125, 28],⟨areaIndex (5,8,9),true,(3399/25000)⟩⟩, .regular ⟨.polynomial 28,[8, 23, 89, 10, 7, 116, 27],⟨areaIndex (0,7,9),true,(154243/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 24, 90, 7, 32, 117, 28],⟨areaIndex (5,7,9),true,(150353/1000000)⟩⟩, .regular ⟨.polynomial 5,[8, 91, 67, 102, 25, 5, 69],⟨areaIndex (1,4,7),true,(17977/125000)⟩⟩,
   .regular ⟨.polynomial 41,[5, 91, 99, 10, 126, 101, 71],⟨areaIndex (0,3,8),true,(28463/250000)⟩⟩, .regular ⟨.polynomial 32,[0, 130, 103],⟨areaIndex (0,3,4),true,(74963/250000)⟩⟩,
   .regular ⟨.polynomial 33,[135, 4, 99],⟨areaIndex (0,3,9),true,(340243/1000000)⟩⟩, .regular ⟨.polynomial 8,[122, 3, 106],⟨areaIndex (1,3,4),true,(41227/125000)⟩⟩,
   .regular ⟨.polynomial 9,[119, 8, 99],⟨areaIndex (1,4,5),true,(342469/1000000)⟩⟩, .regular ⟨.polynomial 10,[105, 102, 6],⟨areaIndex (3,5,9),true,(336353/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[101, 97, 9],⟨areaIndex (4,5,9),true,(8049/25000)⟩⟩, .regular ⟨.polynomial 11,[5],⟨areaIndex (0,1,3),false,(175037/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(175037/250000)⟩, ⟨areaIndex (4,5,9),true,(8049/25000)⟩, ⟨areaIndex (3,5,9),true,(336353/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(342469/1000000)⟩, ⟨areaIndex (1,3,4),true,(41227/125000)⟩, ⟨areaIndex (0,3,9),true,(340243/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(74963/250000)⟩, ⟨areaIndex (0,3,8),true,(28463/250000)⟩, ⟨areaIndex (1,4,7),true,(17977/125000)⟩,
   ⟨areaIndex (5,7,9),true,(150353/1000000)⟩, ⟨areaIndex (0,7,9),true,(154243/1000000)⟩, ⟨areaIndex (5,8,9),true,(3399/25000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 11,[21],⟨areaIndex (0,3,4),false,(160133/250000)⟩⟩, .regular ⟨.polynomial 12,[5],⟨areaIndex (0,1,4),false,(83773/125000)⟩⟩,
   .regular ⟨.polynomial 12,[22],⟨areaIndex (1,3,4),false,(638107/1000000)⟩⟩, .regular ⟨.polynomial 13,[4],⟨areaIndex (3,4,9),false,(558177/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6],⟨areaIndex (3,4,5),false,(67973/125000)⟩⟩, .support 16 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [22, 83] ⟨areaIndex (1,5,9),true,(173831/1000000)⟩,
   .support 36 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [22, 31] ⟨areaIndex (1,8,9),true,(83353/500000)⟩, .support 37 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [22, 36] ⟨areaIndex (1,3,9),true,(118679/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[8, 135, 149, 32, 8],⟨areaIndex (0,1,7),false,(128537/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[9, 136, 150, 33, 143, 21, 116],⟨areaIndex (5,7,8),true,(10143/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[10, 137, 151, 34, 143, 4, 88],⟨areaIndex (5,7,9),false,(202999/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[9, 134, 148, 39, 11, 8],⟨areaIndex (1,3,8),false,(146677/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(146677/250000)⟩, ⟨areaIndex (5,7,9),false,(202999/500000)⟩, ⟨areaIndex (5,7,8),true,(10143/100000)⟩,
   ⟨areaIndex (0,1,7),false,(128537/250000)⟩, ⟨areaIndex (1,3,9),true,(118679/1000000)⟩, ⟨areaIndex (1,8,9),true,(83353/500000)⟩,
   ⟨areaIndex (1,5,9),true,(173831/1000000)⟩, ⟨areaIndex (3,4,5),false,(67973/125000)⟩, ⟨areaIndex (3,4,9),false,(558177/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(638107/1000000)⟩, ⟨areaIndex (0,1,4),false,(83773/125000)⟩, ⟨areaIndex (0,3,4),false,(160133/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,5,9, true⟩,[10, 135, 149, 40, 145, 6, 91],⟨areaIndex (5,8,9),false,(397273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[11, 136, 150, 41, 23, 134, 113],⟨areaIndex (7,8,9),true,(50749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[2, 120, 36, 141, 161, 27, 148],⟨areaIndex (0,5,7),true,(94471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[10, 118, 122, 125, 36, 35, 162],⟨areaIndex (0,1,8),true,(184559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[11, 119, 123, 126, 157, 35, 1],⟨areaIndex (0,7,8),true,(131187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[12, 120, 124, 127, 22, 35, 150],⟨areaIndex (0,8,9),true,(22569/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[13, 121, 125, 128, 14, 96],⟨areaIndex (3,8,9),false,(245491/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,1, false⟩,[15, 119, 124, 130, 40, 39, 164],⟨areaIndex (0,1,7),true,(91099/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[16, 120, 125, 131, 37, 23, 14],⟨areaIndex (1,5,7),true,(243199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[17, 121, 126, 132, 37, 144, 14],⟨areaIndex (1,7,8),true,(71913/500000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 163, 149],⟨areaIndex (0,1,3),true,(184099/500000)⟩⟩, .regular ⟨.polynomial 19,[7, 160, 146],⟨areaIndex (0,1,4),true,(370559/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(370559/1000000)⟩, ⟨areaIndex (0,1,3),true,(184099/500000)⟩, ⟨areaIndex (1,7,8),true,(71913/500000)⟩,
   ⟨areaIndex (1,5,7),true,(243199/1000000)⟩, ⟨areaIndex (0,1,7),true,(91099/500000)⟩, ⟨areaIndex (3,8,9),false,(245491/500000)⟩,
   ⟨areaIndex (0,8,9),true,(22569/125000)⟩, ⟨areaIndex (0,7,8),true,(131187/1000000)⟩, ⟨areaIndex (0,1,8),true,(184559/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(94471/1000000)⟩, ⟨areaIndex (7,8,9),true,(50749/500000)⟩, ⟨areaIndex (5,8,9),false,(397273/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 20,[161, 7, 125],⟨areaIndex (0,4,7),true,(317187/1000000)⟩⟩, .regular ⟨.polynomial 21,[162, 7, 124],⟨areaIndex (0,4,9),true,(45819/125000)⟩⟩,
   .regular ⟨.polynomial 38,[153, 5, 134],⟨areaIndex (1,3,5),true,(429199/1000000)⟩⟩, .regular ⟨.polynomial 22,[154, 5, 133],⟨areaIndex (1,3,8),true,(164913/500000)⟩⟩,
   .regular ⟨.polynomial 24,[134, 133, 14],⟨areaIndex (3,8,9),true,(143749/500000)⟩⟩, .regular ⟨.polynomial 25,[132, 130, 19],⟨areaIndex (4,5,7),true,(28743/100000)⟩⟩,
   .regular ⟨.polynomial 42,[180, 38, 6, 160, 21],⟨areaIndex (1,2,4),true,(93041/1000000)⟩⟩, .regular ⟨.polynomial 43,[165, 33, 164, 138, 18],⟨areaIndex (0,3,5),true,(100509/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[146, 132, 145, 33, 21],⟨areaIndex (2,4,9),true,(23763/250000)⟩⟩, .regular ⟨.polynomial 26,[6, 170, 140, 9, 5, 172, 32],⟨areaIndex (1,5,8),true,(82003/500000)⟩⟩,
   .regular ⟨.polynomial 27,[141, 8, 5, 173, 36, 171, 33],⟨areaIndex (5,8,9),true,(71899/500000)⟩⟩, .regular ⟨.polynomial 28,[10, 27, 135, 12, 9, 162, 32],⟨areaIndex (0,7,9),true,(166077/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(166077/1000000)⟩, ⟨areaIndex (5,8,9),true,(71899/500000)⟩, ⟨areaIndex (1,5,8),true,(82003/500000)⟩,
   ⟨areaIndex (2,4,9),true,(23763/250000)⟩, ⟨areaIndex (0,3,5),true,(100509/1000000)⟩, ⟨areaIndex (1,2,4),true,(93041/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(28743/100000)⟩, ⟨areaIndex (3,8,9),true,(143749/500000)⟩, ⟨areaIndex (1,3,8),true,(164913/500000)⟩,
   ⟨areaIndex (1,3,5),true,(429199/1000000)⟩, ⟨areaIndex (0,4,9),true,(45819/125000)⟩, ⟨areaIndex (0,4,7),true,(317187/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 40,[6, 28, 136, 9, 37, 163, 33],⟨areaIndex (5,7,9),true,(81467/500000)⟩⟩, .regular ⟨.polynomial 29,[176, 8, 170, 147, 11, 144, 116],⟨areaIndex (0,3,8),true,(115573/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 138, 32, 149, 30, 8, 116],⟨areaIndex (1,4,7),true,(75019/500000)⟩⟩, .regular ⟨.polynomial 32,[1, 176, 149],⟨areaIndex (0,3,4),true,(301573/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[181, 4, 145],⟨areaIndex (0,3,9),true,(352077/1000000)⟩⟩, .regular ⟨.polynomial 8,[168, 2, 152],⟨areaIndex (1,3,4),true,(168019/500000)⟩⟩,
   .regular ⟨.polynomial 9,[165, 8, 145],⟨areaIndex (1,4,5),true,(175003/500000)⟩⟩, .regular ⟨.polynomial 10,[151, 148, 6],⟨areaIndex (3,5,9),true,(174467/500000)⟩⟩,
   .regular ⟨.polynomial 35,[147, 143, 9],⟨areaIndex (4,5,9),true,(164899/500000)⟩⟩, .regular ⟨.polynomial 11,[5],⟨areaIndex (0,1,3),false,(698427/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[23],⟨areaIndex (0,3,4),false,(315901/500000)⟩⟩, .regular ⟨.polynomial 12,[5],⟨areaIndex (0,1,4),false,(331981/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(331981/500000)⟩, ⟨areaIndex (0,3,4),false,(315901/500000)⟩, ⟨areaIndex (0,1,3),false,(698427/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(164899/500000)⟩, ⟨areaIndex (3,5,9),true,(174467/500000)⟩, ⟨areaIndex (1,4,5),true,(175003/500000)⟩,
   ⟨areaIndex (1,3,4),true,(168019/500000)⟩, ⟨areaIndex (0,3,9),true,(352077/1000000)⟩, ⟨areaIndex (0,3,4),true,(301573/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(75019/500000)⟩, ⟨areaIndex (0,3,8),true,(115573/1000000)⟩, ⟨areaIndex (5,7,9),true,(81467/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 12,[24],⟨areaIndex (1,3,4),false,(629441/1000000)⟩⟩, .regular ⟨.polynomial 13,[4],⟨areaIndex (3,4,9),false,(550339/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6],⟨areaIndex (3,4,5),false,(531203/1000000)⟩⟩, .support 16 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [24, 129] ⟨areaIndex (1,5,9),true,(5531/31250)⟩,
   .support 36 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [24, 33] ⟨areaIndex (1,8,9),true,(21441/125000)⟩, .support 37 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [24, 41] ⟨areaIndex (1,3,9),true,(30653/250000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[8, 181, 195, 34, 8],⟨areaIndex (0,1,7),false,(512427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[9, 182, 196, 35, 189, 21, 162],⟨areaIndex (5,7,8),true,(51227/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[10, 183, 197, 36, 189, 4, 134],⟨areaIndex (5,7,9),false,(50637/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[9, 180, 194, 41, 11, 8],⟨areaIndex (1,3,8),false,(36339/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,5,9, true⟩,[10, 181, 195, 42, 191, 6, 137],⟨areaIndex (5,8,9),false,(9873/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[11, 182, 196, 43, 23, 180, 159],⟨areaIndex (7,8,9),true,(20647/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(20647/200000)⟩, ⟨areaIndex (5,8,9),false,(9873/25000)⟩, ⟨areaIndex (1,3,8),false,(36339/62500)⟩,
   ⟨areaIndex (5,7,9),false,(50637/125000)⟩, ⟨areaIndex (5,7,8),true,(51227/500000)⟩, ⟨areaIndex (0,1,7),false,(512427/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(30653/250000)⟩, ⟨areaIndex (1,8,9),true,(21441/125000)⟩, ⟨areaIndex (1,5,9),true,(5531/31250)⟩,
   ⟨areaIndex (3,4,5),false,(531203/1000000)⟩, ⟨areaIndex (3,4,9),false,(550339/1000000)⟩, ⟨areaIndex (1,3,4),false,(629441/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 171, 21, 187, 189, 177, 27],⟨areaIndex (2,7,9),true,(93303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[3, 167, 39, 188, 208, 29, 195],⟨areaIndex (0,5,7),true,(94857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[11, 165, 169, 172, 39, 38, 209],⟨areaIndex (0,1,8),true,(189773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[12, 166, 170, 173, 204, 38, 1],⟨areaIndex (0,7,8),true,(66287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[13, 167, 171, 174, 23, 38, 197],⟨areaIndex (0,8,9),true,(186249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[14, 168, 172, 175, 15, 143],⟨areaIndex (3,8,9),false,(487/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,1, false⟩,[16, 166, 171, 177, 43, 42, 211],⟨areaIndex (0,1,7),true,(23301/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[17, 167, 172, 178, 199, 36, 196],⟨areaIndex (1,2,7),true,(46503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[18, 168, 173, 179, 41, 25, 16],⟨areaIndex (1,5,7),true,(15553/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[19, 169, 174, 180, 41, 192, 16],⟨areaIndex (1,7,8),true,(14629/100000)⟩⟩,
   .regular ⟨.polynomial 18,[3, 211, 197],⟨areaIndex (0,1,3),true,(46551/125000)⟩⟩, .regular ⟨.polynomial 19,[8, 208, 194],⟨areaIndex (0,1,4),true,(375773/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(375773/1000000)⟩, ⟨areaIndex (0,1,3),true,(46551/125000)⟩, ⟨areaIndex (1,7,8),true,(14629/100000)⟩,
   ⟨areaIndex (1,5,7),true,(15553/62500)⟩, ⟨areaIndex (1,2,7),true,(46503/500000)⟩, ⟨areaIndex (0,1,7),true,(23301/125000)⟩,
   ⟨areaIndex (3,8,9),false,(487/1000)⟩, ⟨areaIndex (0,8,9),true,(186249/1000000)⟩, ⟨areaIndex (0,7,8),true,(66287/500000)⟩,
   ⟨areaIndex (0,1,8),true,(189773/1000000)⟩, ⟨areaIndex (0,5,7),true,(94857/1000000)⟩, ⟨areaIndex (2,7,9),true,(93303/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 20,[209, 8, 173],⟨areaIndex (0,4,7),true,(159287/500000)⟩⟩, .regular ⟨.polynomial 21,[210, 8, 172],⟨areaIndex (0,4,9),true,(372249/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[201, 5, 182],⟨areaIndex (1,3,5),true,(13589/31250)⟩⟩, .regular ⟨.polynomial 22,[202, 5, 181],⟨areaIndex (1,3,8),true,(33229/100000)⟩⟩,
   .regular ⟨.polynomial 24,[182, 181, 16],⟨areaIndex (3,8,9),true,(57847/200000)⟩⟩, .regular ⟨.polynomial 25,[180, 178, 21],⟨areaIndex (4,5,7),true,(144227/500000)⟩⟩,
   .regular ⟨.polynomial 42,[228, 39, 6, 10, 23],⟨areaIndex (1,2,4),true,(95433/1000000)⟩⟩, .regular ⟨.polynomial 43,[213, 35, 212, 186, 20],⟨areaIndex (0,3,5),true,(104071/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[194, 180, 19, 35, 23],⟨areaIndex (2,4,9),true,(9731/100000)⟩⟩, .regular ⟨.polynomial 26,[6, 218, 188, 9, 5, 220, 34],⟨areaIndex (1,5,8),true,(84117/500000)⟩⟩,
   .regular ⟨.polynomial 27,[189, 8, 5, 221, 38, 219, 35],⟨areaIndex (5,8,9),true,(148731/1000000)⟩⟩, .regular ⟨.polynomial 28,[10, 29, 183, 12, 9, 210, 34],⟨areaIndex (0,7,9),true,(172079/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(172079/1000000)⟩, ⟨areaIndex (5,8,9),true,(148731/1000000)⟩, ⟨areaIndex (1,5,8),true,(84117/500000)⟩,
   ⟨areaIndex (2,4,9),true,(9731/100000)⟩, ⟨areaIndex (0,3,5),true,(104071/1000000)⟩, ⟨areaIndex (1,2,4),true,(95433/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(144227/500000)⟩, ⟨areaIndex (3,8,9),true,(57847/200000)⟩, ⟨areaIndex (1,3,8),true,(33229/100000)⟩,
   ⟨areaIndex (1,3,5),true,(13589/31250)⟩, ⟨areaIndex (0,4,9),true,(372249/1000000)⟩, ⟨areaIndex (0,4,7),true,(159287/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 40,[6, 30, 184, 9, 39, 211, 35],⟨areaIndex (5,7,9),true,(33833/200000)⟩⟩, .regular ⟨.polynomial 5,[10, 185, 33, 196, 31, 7, 163],⟨areaIndex (1,4,7),true,(15349/100000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 185, 193, 12, 220, 195, 165],⟨areaIndex (0,3,8),true,(116853/1000000)⟩⟩, .regular ⟨.polynomial 32,[0, 224, 197],⟨areaIndex (0,3,4),true,(302853/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[229, 4, 193],⟨areaIndex (0,3,9),true,(358079/1000000)⟩⟩, .regular ⟨.polynomial 8,[216, 3, 200],⟨areaIndex (1,3,4),true,(33949/100000)⟩⟩,
   .regular ⟨.polynomial 9,[213, 8, 193],⟨areaIndex (1,4,5),true,(177117/500000)⟩⟩, .regular ⟨.polynomial 10,[199, 196, 6],⟨areaIndex (3,5,9),true,(71033/200000)⟩⟩,
   .regular ⟨.polynomial 35,[195, 191, 9],⟨areaIndex (4,5,9),true,(334731/1000000)⟩⟩, .regular ⟨.polynomial 11,[5],⟨areaIndex (0,1,3),false,(697147/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[23],⟨areaIndex (0,3,4),false,(78449/125000)⟩⟩, .regular ⟨.polynomial 12,[5],⟨areaIndex (0,1,4),false,(66051/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(66051/100000)⟩, ⟨areaIndex (0,3,4),false,(78449/125000)⟩, ⟨areaIndex (0,1,3),false,(697147/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(334731/1000000)⟩, ⟨areaIndex (3,5,9),true,(71033/200000)⟩, ⟨areaIndex (1,4,5),true,(177117/500000)⟩,
   ⟨areaIndex (1,3,4),true,(33949/100000)⟩, ⟨areaIndex (0,3,9),true,(358079/1000000)⟩, ⟨areaIndex (0,3,4),true,(302853/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(116853/1000000)⟩, ⟨areaIndex (1,4,7),true,(15349/100000)⟩, ⟨areaIndex (5,7,9),true,(33833/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 12,[24],⟨areaIndex (1,3,4),false,(624227/1000000)⟩⟩, .regular ⟨.polynomial 13,[4],⟨areaIndex (3,4,9),false,(272703/500000)⟩⟩,
   .regular ⟨.polynomial 14,[6],⟨areaIndex (3,4,5),false,(131243/250000)⟩⟩, .support 16 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [24, 177] ⟨areaIndex (1,5,9),true,(179321/1000000)⟩,
   .support 36 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [24, 34] ⟨areaIndex (1,8,9),true,(174103/1000000)⟩, .support 37 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [24, 43] ⟨areaIndex (1,3,9),true,(124847/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[8, 229, 243, 35, 8],⟨areaIndex (0,1,7),false,(511147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[9, 230, 244, 36, 237, 21, 210],⟨areaIndex (5,7,8),true,(25759/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[10, 231, 245, 37, 237, 4, 182],⟨areaIndex (5,7,9),false,(16177/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[9, 228, 242, 42, 11, 8],⟨areaIndex (1,3,8),false,(289019/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,5,9, true⟩,[10, 229, 243, 43, 239, 6, 185],⟨areaIndex (5,8,9),false,(196757/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[11, 230, 244, 44, 23, 228, 207],⟨areaIndex (7,8,9),true,(52067/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(52067/500000)⟩, ⟨areaIndex (5,8,9),false,(196757/500000)⟩, ⟨areaIndex (1,3,8),false,(289019/500000)⟩,
   ⟨areaIndex (5,7,9),false,(16177/40000)⟩, ⟨areaIndex (5,7,8),true,(25759/250000)⟩, ⟨areaIndex (0,1,7),false,(511147/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(124847/1000000)⟩, ⟨areaIndex (1,8,9),true,(174103/1000000)⟩, ⟨areaIndex (1,5,9),true,(179321/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(131243/250000)⟩, ⟨areaIndex (3,4,9),false,(272703/500000)⟩, ⟨areaIndex (1,3,4),false,(624227/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 219, 22, 235, 237, 225, 27],⟨areaIndex (2,7,9),true,(46821/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[3, 215, 39, 236, 256, 29, 243],⟨areaIndex (0,5,7),true,(95801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[11, 213, 217, 220, 39, 38, 257],⟨areaIndex (0,1,8),true,(192591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[12, 214, 218, 221, 252, 38, 1],⟨areaIndex (0,7,8),true,(133457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[13, 215, 219, 222, 23, 38, 245],⟨areaIndex (0,8,9),true,(47357/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[14, 216, 220, 223, 15, 191],⟨areaIndex (3,8,9),false,(121193/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,1, false⟩,[16, 214, 219, 225, 43, 42, 259],⟨areaIndex (0,1,7),true,(9443/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[17, 215, 220, 226, 247, 36, 244],⟨areaIndex (1,2,7),true,(46707/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[18, 216, 221, 227, 41, 25, 16],⟨areaIndex (1,5,7),true,(252717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[19, 217, 222, 228, 41, 240, 16],⟨areaIndex (1,7,8),true,(147631/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[3, 259, 245],⟨areaIndex (0,1,3),true,(18743/50000)⟩⟩, .regular ⟨.polynomial 19,[8, 256, 242],⟨areaIndex (0,1,4),true,(378591/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(378591/1000000)⟩, ⟨areaIndex (0,1,3),true,(18743/50000)⟩, ⟨areaIndex (1,7,8),true,(147631/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(252717/1000000)⟩, ⟨areaIndex (1,2,7),true,(46707/500000)⟩, ⟨areaIndex (0,1,7),true,(9443/50000)⟩,
   ⟨areaIndex (3,8,9),false,(121193/250000)⟩, ⟨areaIndex (0,8,9),true,(47357/250000)⟩, ⟨areaIndex (0,7,8),true,(133457/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(192591/1000000)⟩, ⟨areaIndex (0,5,7),true,(95801/1000000)⟩, ⟨areaIndex (2,7,9),true,(46821/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 20,[257, 8, 221],⟨areaIndex (0,4,7),true,(319457/1000000)⟩⟩, .regular ⟨.polynomial 21,[258, 8, 220],⟨areaIndex (0,4,9),true,(93857/250000)⟩⟩,
   .regular ⟨.polynomial 38,[249, 5, 230],⟨areaIndex (1,3,5),true,(438717/1000000)⟩⟩, .regular ⟨.polynomial 22,[250, 5, 229],⟨areaIndex (1,3,8),true,(333631/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[230, 229, 16],⟨areaIndex (3,8,9),true,(145067/500000)⟩⟩, .regular ⟨.polynomial 25,[228, 226, 21],⟨areaIndex (4,5,7),true,(72259/250000)⟩⟩,
   .regular ⟨.polynomial 42,[276, 40, 6, 10, 23],⟨areaIndex (1,2,4),true,(19423/200000)⟩⟩, .regular ⟨.polynomial 43,[261, 35, 260, 234, 20],⟨areaIndex (0,3,5),true,(21183/200000)⟩⟩,
   .regular ⟨.polynomial 44,[242, 228, 19, 35, 23],⟨areaIndex (2,4,9),true,(9889/100000)⟩⟩, .regular ⟨.polynomial 26,[6, 266, 236, 9, 5, 268, 34],⟨areaIndex (1,5,8),true,(21319/125000)⟩⟩,
   .regular ⟨.polynomial 27,[237, 8, 5, 269, 38, 267, 35],⟨areaIndex (5,8,9),true,(18907/125000)⟩⟩, .regular ⟨.polynomial 28,[10, 29, 231, 12, 9, 258, 34],⟨areaIndex (0,7,9),true,(175673/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(175673/1000000)⟩, ⟨areaIndex (5,8,9),true,(18907/125000)⟩, ⟨areaIndex (1,5,8),true,(21319/125000)⟩,
   ⟨areaIndex (2,4,9),true,(9889/100000)⟩, ⟨areaIndex (0,3,5),true,(21183/200000)⟩, ⟨areaIndex (1,2,4),true,(19423/200000)⟩,
   ⟨areaIndex (4,5,7),true,(72259/250000)⟩, ⟨areaIndex (3,8,9),true,(145067/500000)⟩, ⟨areaIndex (1,3,8),true,(333631/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(438717/1000000)⟩, ⟨areaIndex (0,4,9),true,(93857/250000)⟩, ⟨areaIndex (0,4,7),true,(319457/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 40,[6, 30, 232, 9, 39, 259, 35],⟨areaIndex (5,7,9),true,(173039/1000000)⟩⟩, .regular ⟨.polynomial 5,[10, 233, 33, 244, 31, 7, 211],⟨areaIndex (1,4,7),true,(155643/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 233, 241, 12, 268, 243, 213],⟨areaIndex (0,3,8),true,(11763/100000)⟩⟩, .regular ⟨.polynomial 32,[0, 272, 245],⟨areaIndex (0,3,4),true,(30363/100000)⟩⟩,
   .regular ⟨.polynomial 33,[277, 4, 241],⟨areaIndex (0,3,9),true,(361673/1000000)⟩⟩, .regular ⟨.polynomial 8,[264, 3, 248],⟨areaIndex (1,3,4),true,(341643/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[261, 8, 241],⟨areaIndex (1,4,5),true,(44569/125000)⟩⟩, .regular ⟨.polynomial 10,[247, 244, 6],⟨areaIndex (3,5,9),true,(359039/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[243, 239, 9],⟨areaIndex (4,5,9),true,(42157/125000)⟩⟩, .regular ⟨.polynomial 11,[5],⟨areaIndex (0,1,3),false,(69637/100000)⟩⟩,
   .regular ⟨.polynomial 11,[23],⟨areaIndex (0,3,4),false,(31257/50000)⟩⟩, .regular ⟨.polynomial 12,[5],⟨areaIndex (0,1,4),false,(658357/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(658357/1000000)⟩, ⟨areaIndex (0,3,4),false,(31257/50000)⟩, ⟨areaIndex (0,1,3),false,(69637/100000)⟩,
   ⟨areaIndex (4,5,9),true,(42157/125000)⟩, ⟨areaIndex (3,5,9),true,(359039/1000000)⟩, ⟨areaIndex (1,4,5),true,(44569/125000)⟩,
   ⟨areaIndex (1,3,4),true,(341643/1000000)⟩, ⟨areaIndex (0,3,9),true,(361673/1000000)⟩, ⟨areaIndex (0,3,4),true,(30363/100000)⟩,
   ⟨areaIndex (0,3,8),true,(11763/100000)⟩, ⟨areaIndex (1,4,7),true,(155643/1000000)⟩, ⟨areaIndex (5,7,9),true,(173039/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 12,[24],⟨areaIndex (1,3,4),false,(621409/1000000)⟩⟩, .regular ⟨.polynomial 13,[4],⟨areaIndex (3,4,9),false,(542881/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6],⟨areaIndex (3,4,5),false,(260549/500000)⟩⟩, .support 16 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [24, 225] ⟨areaIndex (1,5,9),true,(180917/1000000)⟩,
   .support 36 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [24, 34] ⟨areaIndex (1,8,9),true,(43883/250000)⟩, .support 37 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [24, 43] ⟨areaIndex (1,3,9),true,(31549/250000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[8, 277, 291, 35, 8],⟨areaIndex (0,1,7),false,(51037/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[9, 278, 292, 36, 285, 21, 258],⟨areaIndex (5,7,8),true,(103357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[10, 279, 293, 37, 285, 4, 230],⟨areaIndex (5,7,9),false,(403993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[9, 276, 290, 42, 11, 8],⟨areaIndex (1,3,8),false,(72009/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,5,9, true⟩,[10, 277, 291, 43, 287, 6, 233],⟨areaIndex (5,8,9),false,(39261/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[11, 278, 292, 44, 23, 276, 255],⟨areaIndex (7,8,9),true,(52339/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(52339/500000)⟩, ⟨areaIndex (5,8,9),false,(39261/100000)⟩, ⟨areaIndex (1,3,8),false,(72009/125000)⟩,
   ⟨areaIndex (5,7,9),false,(403993/1000000)⟩, ⟨areaIndex (5,7,8),true,(103357/1000000)⟩, ⟨areaIndex (0,1,7),false,(51037/100000)⟩,
   ⟨areaIndex (1,3,9),true,(31549/250000)⟩, ⟨areaIndex (1,8,9),true,(43883/250000)⟩, ⟨areaIndex (1,5,9),true,(180917/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(260549/500000)⟩, ⟨areaIndex (3,4,9),false,(542881/1000000)⟩, ⟨areaIndex (1,3,4),false,(621409/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 267, 22, 283, 285, 273, 27],⟨areaIndex (2,7,9),true,(93881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[3, 263, 39, 284, 304, 29, 291],⟨areaIndex (0,5,7),true,(96309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[11, 261, 265, 268, 39, 38, 305],⟨areaIndex (0,1,8),true,(6071/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[12, 262, 266, 269, 300, 38, 1],⟨areaIndex (0,7,8),true,(67003/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[13, 263, 267, 270, 23, 38, 293],⟨areaIndex (0,8,9),true,(95677/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[14, 264, 268, 271, 15, 239],⟨areaIndex (3,8,9),false,(7554/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,1, false⟩,[16, 262, 267, 273, 43, 42, 307],⟨areaIndex (0,1,7),true,(190209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[17, 263, 268, 274, 295, 36, 292],⟨areaIndex (1,2,7),true,(11713/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[18, 264, 269, 275, 41, 25, 16],⟨areaIndex (1,5,7),true,(255167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[19, 265, 270, 276, 41, 288, 16],⟨areaIndex (1,7,8),true,(3709/25000)⟩⟩,
   .regular ⟨.polynomial 18,[3, 307, 293],⟨areaIndex (0,1,3),true,(376209/1000000)⟩⟩, .regular ⟨.polynomial 19,[8, 304, 290],⟨areaIndex (0,1,4),true,(23767/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(23767/62500)⟩, ⟨areaIndex (0,1,3),true,(376209/1000000)⟩, ⟨areaIndex (1,7,8),true,(3709/25000)⟩,
   ⟨areaIndex (1,5,7),true,(255167/1000000)⟩, ⟨areaIndex (1,2,7),true,(11713/125000)⟩, ⟨areaIndex (0,1,7),true,(190209/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(7554/15625)⟩, ⟨areaIndex (0,8,9),true,(95677/500000)⟩, ⟨areaIndex (0,7,8),true,(67003/500000)⟩,
   ⟨areaIndex (0,1,8),true,(6071/31250)⟩, ⟨areaIndex (0,5,7),true,(96309/1000000)⟩, ⟨areaIndex (2,7,9),true,(93881/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 20,[305, 8, 269],⟨areaIndex (0,4,7),true,(160003/500000)⟩⟩, .regular ⟨.polynomial 21,[306, 8, 268],⟨areaIndex (0,4,9),true,(188677/500000)⟩⟩,
   .regular ⟨.polynomial 38,[297, 5, 278],⟨areaIndex (1,3,5),true,(441167/1000000)⟩⟩, .regular ⟨.polynomial 22,[298, 5, 277],⟨areaIndex (1,3,8),true,(8359/25000)⟩⟩,
   .regular ⟨.polynomial 24,[278, 277, 16],⟨areaIndex (3,8,9),true,(145339/500000)⟩⟩, .regular ⟨.polynomial 25,[276, 274, 21],⟨areaIndex (4,5,7),true,(289357/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[324, 40, 6, 10, 23],⟨areaIndex (1,2,4),true,(98179/1000000)⟩⟩, .regular ⟨.polynomial 43,[309, 35, 308, 282, 20],⟨areaIndex (0,3,5),true,(107077/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[290, 276, 19, 35, 23],⟨areaIndex (2,4,9),true,(99781/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 314, 284, 9, 5, 316, 34],⟨areaIndex (1,5,8),true,(21493/125000)⟩⟩,
   .regular ⟨.polynomial 27,[285, 8, 5, 317, 38, 315, 35],⟨areaIndex (5,8,9),true,(152793/1000000)⟩⟩, .regular ⟨.polynomial 28,[10, 29, 279, 12, 9, 306, 34],⟨areaIndex (0,7,9),true,(35553/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(35553/200000)⟩, ⟨areaIndex (5,8,9),true,(152793/1000000)⟩, ⟨areaIndex (1,5,8),true,(21493/125000)⟩,
   ⟨areaIndex (2,4,9),true,(99781/1000000)⟩, ⟨areaIndex (0,3,5),true,(107077/1000000)⟩, ⟨areaIndex (1,2,4),true,(98179/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(289357/1000000)⟩, ⟨areaIndex (3,8,9),true,(145339/500000)⟩, ⟨areaIndex (1,3,8),true,(8359/25000)⟩,
   ⟨areaIndex (1,3,5),true,(441167/1000000)⟩, ⟨areaIndex (0,4,9),true,(188677/500000)⟩, ⟨areaIndex (0,4,7),true,(160003/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 40,[6, 30, 280, 9, 39, 307, 35],⟨areaIndex (5,7,9),true,(175261/1000000)⟩⟩, .regular ⟨.polynomial 5,[10, 281, 33, 292, 31, 7, 259],⟨areaIndex (1,4,7),true,(31397/200000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 281, 289, 12, 316, 291, 261],⟨areaIndex (0,3,8),true,(118107/1000000)⟩⟩, .regular ⟨.polynomial 32,[0, 320, 293],⟨areaIndex (0,3,4),true,(304107/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[325, 4, 289],⟨areaIndex (0,3,9),true,(72753/200000)⟩⟩, .regular ⟨.polynomial 8,[312, 3, 296],⟨areaIndex (1,3,4),true,(68597/200000)⟩⟩,
   .regular ⟨.polynomial 9,[309, 8, 289],⟨areaIndex (1,4,5),true,(44743/125000)⟩⟩, .regular ⟨.polynomial 10,[295, 292, 6],⟨areaIndex (3,5,9),true,(361261/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[291, 287, 9],⟨areaIndex (4,5,9),true,(338793/1000000)⟩⟩, .regular ⟨.polynomial 11,[5],⟨areaIndex (0,1,3),false,(695893/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[23],⟨areaIndex (0,3,4),false,(623791/1000000)⟩⟩, .regular ⟨.polynomial 12,[5],⟨areaIndex (0,1,4),false,(131403/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(131403/200000)⟩, ⟨areaIndex (0,3,4),false,(623791/1000000)⟩, ⟨areaIndex (0,1,3),false,(695893/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(338793/1000000)⟩, ⟨areaIndex (3,5,9),true,(361261/1000000)⟩, ⟨areaIndex (1,4,5),true,(44743/125000)⟩,
   ⟨areaIndex (1,3,4),true,(68597/200000)⟩, ⟨areaIndex (0,3,9),true,(72753/200000)⟩, ⟨areaIndex (0,3,4),true,(304107/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(118107/1000000)⟩, ⟨areaIndex (1,4,7),true,(31397/200000)⟩, ⟨areaIndex (5,7,9),true,(175261/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 12,[24],⟨areaIndex (1,3,4),false,(38733/62500)⟩⟩, .regular ⟨.polynomial 13,[4],⟨areaIndex (3,4,9),false,(16917/31250)⟩⟩,
   .regular ⟨.polynomial 14,[6],⟨areaIndex (3,4,5),false,(129719/250000)⟩⟩, .support 16 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [24, 273] ⟨areaIndex (1,5,9),true,(181927/1000000)⟩,
   .support 36 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [24, 34] ⟨areaIndex (1,8,9),true,(35269/200000)⟩, .support 37 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [24, 43] ⟨areaIndex (1,3,9),true,(126991/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[8, 325, 339, 35, 8],⟨areaIndex (0,1,7),false,(509893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[9, 326, 340, 36, 333, 21, 306],⟨areaIndex (5,7,8),true,(2071/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[10, 327, 341, 37, 333, 4, 278],⟨areaIndex (5,7,9),false,(403723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[9, 324, 338, 42, 11, 8],⟨areaIndex (1,3,8),false,(574869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,5,9, true⟩,[10, 325, 339, 43, 335, 6, 281],⟨areaIndex (5,8,9),false,(392041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[11, 326, 340, 44, 23, 324, 303],⟨areaIndex (7,8,9),true,(52499/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(52499/500000)⟩, ⟨areaIndex (5,8,9),false,(392041/1000000)⟩, ⟨areaIndex (1,3,8),false,(574869/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(403723/1000000)⟩, ⟨areaIndex (5,7,8),true,(2071/20000)⟩, ⟨areaIndex (0,1,7),false,(509893/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(126991/1000000)⟩, ⟨areaIndex (1,8,9),true,(35269/200000)⟩, ⟨areaIndex (1,5,9),true,(181927/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(129719/250000)⟩, ⟨areaIndex (3,4,9),false,(16917/31250)⟩, ⟨areaIndex (1,3,4),false,(38733/62500)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 315, 22, 331, 333, 321, 27],⟨areaIndex (2,7,9),true,(94017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[3, 311, 39, 332, 352, 29, 339],⟨areaIndex (0,5,7),true,(12079/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[11, 309, 313, 316, 39, 38, 353],⟨areaIndex (0,1,8),true,(195249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[12, 310, 314, 317, 348, 38, 1],⟨areaIndex (0,7,8),true,(67169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[13, 311, 315, 318, 23, 38, 341],⟨areaIndex (0,8,9),true,(38499/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[14, 312, 316, 319, 15, 287],⟨areaIndex (3,8,9),false,(482677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,1, false⟩,[16, 310, 315, 321, 43, 42, 355],⟨areaIndex (0,1,7),true,(38201/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[17, 311, 316, 322, 343, 36, 340],⟨areaIndex (1,2,7),true,(93889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[18, 312, 317, 323, 41, 25, 16],⟨areaIndex (1,5,7),true,(256701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[19, 313, 318, 324, 41, 336, 16],⟨areaIndex (1,7,8),true,(74391/500000)⟩⟩,
   .regular ⟨.polynomial 18,[3, 355, 341],⟨areaIndex (0,1,3),true,(75401/200000)⟩⟩, .regular ⟨.polynomial 19,[8, 352, 338],⟨areaIndex (0,1,4),true,(381249/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(381249/1000000)⟩, ⟨areaIndex (0,1,3),true,(75401/200000)⟩, ⟨areaIndex (1,7,8),true,(74391/500000)⟩,
   ⟨areaIndex (1,5,7),true,(256701/1000000)⟩, ⟨areaIndex (1,2,7),true,(93889/1000000)⟩, ⟨areaIndex (0,1,7),true,(38201/200000)⟩,
   ⟨areaIndex (3,8,9),false,(482677/1000000)⟩, ⟨areaIndex (0,8,9),true,(38499/200000)⟩, ⟨areaIndex (0,7,8),true,(67169/500000)⟩,
   ⟨areaIndex (0,1,8),true,(195249/1000000)⟩, ⟨areaIndex (0,5,7),true,(12079/125000)⟩, ⟨areaIndex (2,7,9),true,(94017/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 20,[353, 8, 317],⟨areaIndex (0,4,7),true,(160169/500000)⟩⟩, .regular ⟨.polynomial 21,[354, 8, 316],⟨areaIndex (0,4,9),true,(75699/200000)⟩⟩,
   .regular ⟨.polynomial 38,[345, 5, 326],⟨areaIndex (1,3,5),true,(442701/1000000)⟩⟩, .regular ⟨.polynomial 22,[346, 5, 325],⟨areaIndex (1,3,8),true,(167391/500000)⟩⟩,
   .regular ⟨.polynomial 24,[326, 325, 16],⟨areaIndex (3,8,9),true,(145499/500000)⟩⟩, .regular ⟨.polynomial 25,[324, 322, 21],⟨areaIndex (4,5,7),true,(5791/20000)⟩⟩,
   .regular ⟨.polynomial 42,[372, 40, 6, 10, 23],⟨areaIndex (1,2,4),true,(98833/1000000)⟩⟩, .regular ⟨.polynomial 43,[357, 35, 356, 330, 20],⟨areaIndex (0,3,5),true,(107759/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[338, 324, 19, 35, 23],⟨areaIndex (2,4,9),true,(100319/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 362, 332, 9, 5, 364, 34],⟨areaIndex (1,5,8),true,(172753/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[333, 8, 5, 365, 38, 363, 35],⟨areaIndex (5,8,9),true,(153673/1000000)⟩⟩, .regular ⟨.polynomial 28,[10, 29, 327, 12, 9, 354, 34],⟨areaIndex (0,7,9),true,(22377/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(22377/125000)⟩, ⟨areaIndex (5,8,9),true,(153673/1000000)⟩, ⟨areaIndex (1,5,8),true,(172753/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(100319/1000000)⟩, ⟨areaIndex (0,3,5),true,(107759/1000000)⟩, ⟨areaIndex (1,2,4),true,(98833/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(5791/20000)⟩, ⟨areaIndex (3,8,9),true,(145499/500000)⟩, ⟨areaIndex (1,3,8),true,(167391/500000)⟩,
   ⟨areaIndex (1,3,5),true,(442701/1000000)⟩, ⟨areaIndex (0,4,9),true,(75699/200000)⟩, ⟨areaIndex (0,4,7),true,(160169/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 40,[6, 30, 328, 9, 39, 355, 35],⟨areaIndex (5,7,9),true,(5519/31250)⟩⟩, .regular ⟨.polynomial 5,[10, 329, 33, 340, 31, 7, 307],⟨areaIndex (1,4,7),true,(78901/500000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 329, 337, 12, 364, 339, 309],⟨areaIndex (0,3,8),true,(11839/100000)⟩⟩, .regular ⟨.polynomial 32,[0, 368, 341],⟨areaIndex (0,3,4),true,(30439/100000)⟩⟩,
   .regular ⟨.polynomial 33,[373, 4, 337],⟨areaIndex (0,3,9),true,(45627/125000)⟩⟩, .regular ⟨.polynomial 8,[360, 3, 344],⟨areaIndex (1,3,4),true,(171901/500000)⟩⟩,
   .regular ⟨.polynomial 9,[357, 8, 337],⟨areaIndex (1,4,5),true,(358753/1000000)⟩⟩, .regular ⟨.polynomial 10,[343, 340, 6],⟨areaIndex (3,5,9),true,(22663/62500)⟩⟩,
   .regular ⟨.polynomial 35,[339, 335, 9],⟨areaIndex (4,5,9),true,(339673/1000000)⟩⟩, .regular ⟨.polynomial 11,[5],⟨areaIndex (0,1,3),false,(69561/100000)⟩⟩,
   .regular ⟨.polynomial 11,[23],⟨areaIndex (0,3,4),false,(124599/200000)⟩⟩, .regular ⟨.polynomial 12,[5],⟨areaIndex (0,1,4),false,(328099/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(328099/500000)⟩, ⟨areaIndex (0,3,4),false,(124599/200000)⟩, ⟨areaIndex (0,1,3),false,(69561/100000)⟩,
   ⟨areaIndex (4,5,9),true,(339673/1000000)⟩, ⟨areaIndex (3,5,9),true,(22663/62500)⟩, ⟨areaIndex (1,4,5),true,(358753/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(171901/500000)⟩, ⟨areaIndex (0,3,9),true,(45627/125000)⟩, ⟨areaIndex (0,3,4),true,(30439/100000)⟩,
   ⟨areaIndex (0,3,8),true,(11839/100000)⟩, ⟨areaIndex (1,4,7),true,(78901/500000)⟩, ⟨areaIndex (5,7,9),true,(5519/31250)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 12,[24],⟨areaIndex (1,3,4),false,(618751/1000000)⟩⟩, .regular ⟨.polynomial 13,[4],⟨areaIndex (3,4,9),false,(33779/62500)⟩⟩,
   .regular ⟨.polynomial 14,[6],⟨areaIndex (3,4,5),false,(517529/1000000)⟩⟩, .support 16 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [24, 321] ⟨areaIndex (1,5,9),true,(1141/6250)⟩,
   .support 36 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [24, 34] ⟨areaIndex (1,8,9),true,(176823/1000000)⟩, .support 37 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [24, 43] ⟨areaIndex (1,3,9),true,(127473/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[8, 373, 387, 35, 8],⟨areaIndex (0,1,7),false,(50961/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[9, 374, 388, 36, 381, 21, 354],⟨areaIndex (5,7,8),true,(51831/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[10, 375, 389, 37, 381, 4, 326],⟨areaIndex (5,7,9),false,(201779/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[9, 372, 386, 42, 11, 8],⟨areaIndex (1,3,8),false,(143539/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,5,9, true⟩,[10, 373, 387, 43, 383, 6, 329],⟨areaIndex (5,8,9),false,(391691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[11, 374, 388, 44, 23, 372, 351],⟨areaIndex (7,8,9),true,(10519/100000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(10519/100000)⟩, ⟨areaIndex (5,8,9),false,(391691/1000000)⟩, ⟨areaIndex (1,3,8),false,(143539/250000)⟩,
   ⟨areaIndex (5,7,9),false,(201779/500000)⟩, ⟨areaIndex (5,7,8),true,(51831/500000)⟩, ⟨areaIndex (0,1,7),false,(50961/100000)⟩,
   ⟨areaIndex (1,3,9),true,(127473/1000000)⟩, ⟨areaIndex (1,8,9),true,(176823/1000000)⟩, ⟨areaIndex (1,5,9),true,(1141/6250)⟩,
   ⟨areaIndex (3,4,5),false,(517529/1000000)⟩, ⟨areaIndex (3,4,9),false,(33779/62500)⟩, ⟨areaIndex (1,3,4),false,(618751/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 363, 22, 379, 381, 369, 27],⟨areaIndex (2,7,9),true,(941/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[3, 359, 39, 380, 400, 29, 387],⟨areaIndex (0,5,7),true,(12103/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[11, 357, 361, 364, 39, 38, 401],⟨areaIndex (0,1,8),true,(97917/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[12, 358, 362, 365, 396, 38, 1],⟨areaIndex (0,7,8),true,(134539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[13, 359, 363, 366, 23, 38, 389],⟨areaIndex (0,8,9),true,(6037/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,1, false⟩,[15, 357, 362, 368, 42, 41, 402],⟨areaIndex (0,1,7),true,(19147/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[16, 358, 363, 369, 390, 35, 387],⟨areaIndex (1,2,7),true,(94003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[17, 359, 364, 370, 40, 24, 15],⟨areaIndex (1,5,7),true,(257641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[18, 360, 365, 371, 40, 383, 15],⟨areaIndex (1,7,8),true,(37257/250000)⟩⟩, .regular ⟨.polynomial 18,[3, 402, 388],⟨areaIndex (0,1,3),true,(37747/100000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 399, 385],⟨areaIndex (0,1,4),true,(190917/500000)⟩⟩, .regular ⟨.polynomial 20,[400, 7, 364],⟨areaIndex (0,4,7),true,(320539/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(320539/1000000)⟩, ⟨areaIndex (0,1,4),true,(190917/500000)⟩, ⟨areaIndex (0,1,3),true,(37747/100000)⟩,
   ⟨areaIndex (1,7,8),true,(37257/250000)⟩, ⟨areaIndex (1,5,7),true,(257641/1000000)⟩, ⟨areaIndex (1,2,7),true,(94003/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(19147/100000)⟩, ⟨areaIndex (0,8,9),true,(6037/31250)⟩, ⟨areaIndex (0,7,8),true,(134539/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(97917/500000)⟩, ⟨areaIndex (0,5,7),true,(12103/125000)⟩, ⟨areaIndex (2,7,9),true,(941/10000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 21,[401, 7, 363],⟨areaIndex (0,4,9),true,(23699/62500)⟩⟩, .regular ⟨.polynomial 38,[392, 5, 373],⟨areaIndex (1,3,5),true,(443641/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[393, 5, 372],⟨areaIndex (1,3,8),true,(83757/250000)⟩⟩, .regular ⟨.polynomial 24,[373, 372, 15],⟨areaIndex (3,8,9),true,(29119/100000)⟩⟩,
   .regular ⟨.polynomial 25,[371, 369, 20],⟨areaIndex (4,5,7),true,(144831/500000)⟩⟩, .regular ⟨.polynomial 42,[419, 39, 6, 10, 22],⟨areaIndex (1,2,4),true,(99231/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[404, 34, 403, 377, 19],⟨areaIndex (0,3,5),true,(4327/40000)⟩⟩, .regular ⟨.polynomial 44,[385, 371, 18, 34, 22],⟨areaIndex (2,4,9),true,(20127/200000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 409, 379, 9, 5, 411, 33],⟨areaIndex (1,5,8),true,(86619/500000)⟩⟩, .regular ⟨.polynomial 27,[380, 8, 5, 412, 37, 410, 34],⟨areaIndex (5,8,9),true,(77101/500000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 28, 374, 12, 9, 401, 33],⟨areaIndex (0,7,9),true,(179763/1000000)⟩⟩, .regular ⟨.polynomial 40,[6, 29, 375, 9, 38, 402, 34],⟨areaIndex (5,7,9),true,(177409/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(177409/1000000)⟩, ⟨areaIndex (0,7,9),true,(179763/1000000)⟩, ⟨areaIndex (5,8,9),true,(77101/500000)⟩,
   ⟨areaIndex (1,5,8),true,(86619/500000)⟩, ⟨areaIndex (2,4,9),true,(20127/200000)⟩, ⟨areaIndex (0,3,5),true,(4327/40000)⟩,
   ⟨areaIndex (1,2,4),true,(99231/1000000)⟩, ⟨areaIndex (4,5,7),true,(144831/500000)⟩, ⟨areaIndex (3,8,9),true,(29119/100000)⟩,
   ⟨areaIndex (1,3,8),true,(83757/250000)⟩, ⟨areaIndex (1,3,5),true,(443641/1000000)⟩, ⟨areaIndex (0,4,9),true,(23699/62500)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 5,[10, 376, 32, 387, 30, 7, 354],⟨areaIndex (1,4,7),true,(158301/1000000)⟩⟩, .regular ⟨.polynomial 41,[6, 376, 384, 12, 411, 386, 356],⟨areaIndex (0,3,8),true,(741/6250)⟩⟩,
   .regular ⟨.polynomial 32,[0, 415, 388],⟨areaIndex (0,3,4),true,(3807/12500)⟩⟩, .regular ⟨.polynomial 33,[420, 4, 384],⟨areaIndex (0,3,9),true,(365763/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[407, 3, 391],⟨areaIndex (1,3,4),true,(344301/1000000)⟩⟩, .regular ⟨.polynomial 9,[404, 8, 384],⟨areaIndex (1,4,5),true,(179619/500000)⟩⟩,
   .regular ⟨.polynomial 10,[390, 387, 6],⟨areaIndex (3,5,9),true,(363409/1000000)⟩⟩, .regular ⟨.polynomial 35,[386, 382, 9],⟨areaIndex (4,5,9),true,(170101/500000)⟩⟩,
   .regular ⟨.polynomial 11,[5],⟨areaIndex (0,1,3),false,(8693/12500)⟩⟩, .regular ⟨.polynomial 11,[23],⟨areaIndex (0,3,4),false,(62253/100000)⟩⟩,
   .regular ⟨.polynomial 12,[5],⟨areaIndex (0,1,4),false,(655699/1000000)⟩⟩, .regular ⟨.polynomial 12,[24],⟨areaIndex (1,3,4),false,(309083/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(309083/500000)⟩, ⟨areaIndex (0,1,4),false,(655699/1000000)⟩, ⟨areaIndex (0,3,4),false,(62253/100000)⟩,
   ⟨areaIndex (0,1,3),false,(8693/12500)⟩, ⟨areaIndex (4,5,9),true,(170101/500000)⟩, ⟨areaIndex (3,5,9),true,(363409/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(179619/500000)⟩, ⟨areaIndex (1,3,4),true,(344301/1000000)⟩, ⟨areaIndex (0,3,9),true,(365763/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(3807/12500)⟩, ⟨areaIndex (0,3,8),true,(741/6250)⟩, ⟨areaIndex (1,4,7),true,(158301/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 13,[4],⟨areaIndex (3,4,9),false,(107987/200000)⟩⟩, .regular ⟨.polynomial 14,[6],⟨areaIndex (3,4,5),false,(64591/125000)⟩⟩,
   .support 16 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [24, 368] ⟨areaIndex (1,5,9),true,(182947/1000000)⟩, .support 37 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [23, 41] ⟨areaIndex (1,3,9),true,(1597/12500)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[7, 419, 433, 34, 7],⟨areaIndex (0,1,7),false,(1592/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[8, 420, 434, 35, 427, 20, 400],⟨areaIndex (5,7,8),true,(10373/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[9, 421, 435, 36, 427, 3, 372],⟨areaIndex (5,7,9),false,(201729/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[8, 418, 432, 40, 10, 7],⟨areaIndex (1,3,8),false,(22949/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[9, 419, 433, 41, 21, 417, 396],⟨areaIndex (7,8,9),true,(21061/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[9, 408, 20, 424, 426, 414, 25],⟨areaIndex (2,7,9),true,(23537/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[2, 404, 37, 425, 445, 27, 432],⟨areaIndex (0,5,7),true,(96941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[9, 402, 406, 409, 37, 36, 446],⟨areaIndex (0,1,8),true,(98091/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(98091/500000)⟩, ⟨areaIndex (0,5,7),true,(96941/1000000)⟩, ⟨areaIndex (2,7,9),true,(23537/250000)⟩,
   ⟨areaIndex (7,8,9),true,(21061/200000)⟩, ⟨areaIndex (1,3,8),false,(22949/40000)⟩, ⟨areaIndex (5,7,9),false,(201729/500000)⟩,
   ⟨areaIndex (5,7,8),true,(10373/100000)⟩, ⟨areaIndex (0,1,7),false,(1592/3125)⟩, ⟨areaIndex (1,3,9),true,(1597/12500)⟩,
   ⟨areaIndex (1,5,9),true,(182947/1000000)⟩, ⟨areaIndex (3,4,5),false,(64591/125000)⟩, ⟨areaIndex (3,4,9),false,(107987/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[10, 403, 407, 410, 441, 36, 1],⟨areaIndex (0,7,8),true,(134661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[11, 404, 408, 411, 21, 36, 434],⟨areaIndex (0,8,9),true,(96799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,1, false⟩,[13, 402, 407, 413, 40, 39, 447],⟨areaIndex (0,1,7),true,(191747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[14, 403, 408, 414, 435, 33, 432],⟨areaIndex (1,2,7),true,(94073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[15, 404, 409, 415, 38, 22, 13],⟨areaIndex (1,5,7),true,(129107/500000)⟩⟩, .regular ⟨.polynomial 18,[2, 446, 432],⟨areaIndex (0,1,3),true,(377747/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 443, 429],⟨areaIndex (0,1,4),true,(191091/500000)⟩⟩, .regular ⟨.polynomial 20,[444, 6, 408],⟨areaIndex (0,4,7),true,(320661/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[445, 6, 407],⟨areaIndex (0,4,9),true,(189799/500000)⟩⟩, .regular ⟨.polynomial 38,[436, 4, 417],⟨areaIndex (1,3,5),true,(222107/500000)⟩⟩,
   .regular ⟨.polynomial 24,[416, 415, 13],⟨areaIndex (3,8,9),true,(58261/200000)⟩⟩, .regular ⟨.polynomial 25,[414, 412, 17],⟨areaIndex (4,5,7),true,(28973/100000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(28973/100000)⟩, ⟨areaIndex (3,8,9),true,(58261/200000)⟩, ⟨areaIndex (1,3,5),true,(222107/500000)⟩,
   ⟨areaIndex (0,4,9),true,(189799/500000)⟩, ⟨areaIndex (0,4,7),true,(320661/1000000)⟩, ⟨areaIndex (0,1,4),true,(191091/500000)⟩,
   ⟨areaIndex (0,1,3),true,(377747/1000000)⟩, ⟨areaIndex (1,5,7),true,(129107/500000)⟩, ⟨areaIndex (1,2,7),true,(94073/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(191747/1000000)⟩, ⟨areaIndex (0,8,9),true,(96799/500000)⟩, ⟨areaIndex (0,7,8),true,(134661/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 42,[462, 35, 5, 8, 19],⟨areaIndex (1,2,4),true,(99471/1000000)⟩⟩, .regular ⟨.polynomial 44,[427, 413, 15, 29, 18],⟨areaIndex (2,4,9),true,(12603/125000)⟩⟩,
   .regular ⟨.polynomial 27,[421, 5, 3, 453, 31, 451, 28],⟨areaIndex (5,8,9),true,(38629/250000)⟩⟩, .regular ⟨.polynomial 28,[7, 23, 415, 9, 6, 442, 27],⟨areaIndex (0,7,9),true,(180211/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 24, 416, 6, 32, 443, 28],⟨areaIndex (5,7,9),true,(177891/1000000)⟩⟩, .regular ⟨.polynomial 45,[417, 436, 19, 429, 3, 425, 395],⟨areaIndex (2,4,7),true,(61823/500000)⟩⟩,
   .regular ⟨.polynomial 33,[459, 2, 423],⟨areaIndex (0,3,9),true,(366211/1000000)⟩⟩, .regular ⟨.polynomial 35,[422, 418, 4],⟨areaIndex (4,5,9),true,(85129/250000)⟩⟩,
   .regular ⟨.polynomial 13,[0],⟨areaIndex (3,4,9),false,(539621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[0, 421, 426, 432, 453, 8, 450],⟨areaIndex (1,2,7),true,(18823/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(18823/200000)⟩, ⟨areaIndex (3,4,9),false,(539621/1000000)⟩, ⟨areaIndex (4,5,9),true,(85129/250000)⟩,
   ⟨areaIndex (0,3,9),true,(366211/1000000)⟩, ⟨areaIndex (2,4,7),true,(61823/500000)⟩, ⟨areaIndex (5,7,9),true,(177891/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(180211/1000000)⟩, ⟨areaIndex (5,8,9),true,(38629/250000)⟩, ⟨areaIndex (2,4,9),true,(12603/125000)⟩,
   ⟨areaIndex (1,2,4),true,(99471/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(366211/1000000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(180211/1000000)⟩, ⟨areaIndex (1,2,7),true,(18823/200000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(61823/500000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(58261/200000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(177891/1000000)⟩]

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
  have hsub : exported.all (state34.contains) = true := by decide +kernel
  intro e he
  exact hb35 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmpmpmpmStage0
