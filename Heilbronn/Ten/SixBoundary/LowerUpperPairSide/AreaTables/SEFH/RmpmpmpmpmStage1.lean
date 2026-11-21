module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_FH/rmpmpmpmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmpmpmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(419613/500000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(135963/200000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((68679/200000),(907/1000)), ((174083/1000000),(403849/500000)), ((21133/200000),(578449/1000000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(540789/1000000))]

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
  [⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩, ⟨areaIndex (1,4,5),false,(135963/200000)⟩,
   ⟨areaIndex (0,1,4),false,(166338023127/250000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,3,4),true,(164275547/500000000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩]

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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (173907727/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (135963/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (166338023127/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (164275547/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨5,0,1,3,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .six 1 4 0 3 5 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .six 2 3 4 5 7 9

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 3 5 0 1 4 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 3 5 0 4 8 9

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (0,1,4,8)

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (0,3,4,8)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,4,8,9)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (1,4,5,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (3,5,7,9)

def clause11 : Clause := [(relation11.index facts false).getD []]

def terms12 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[(1,3,4),(3,4,9)]), ((-1023/1000),[(1,3,4)]), ((-1023/1000),[(1,4,9)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms17 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-1023/1000),[(1,3,5)]), ((-1023/1000),[(1,5,9)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def relation23 : Relation := .fan (3,8,9) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 0 4 1 3 5 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 0 4 3 5 8 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 1 3 0 4 7 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 4 9 0 3 5 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 7 9 1 3 4 5

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,3,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (4,5,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def terms31 : SignedPoly := [((1),[(1,3,8),(3,8,9)]), ((-1023/1000),[(1,3,8)]), ((-1023/1000),[(1,8,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms32 : SignedPoly := [((1),[(3,8,9),(1,3,8)]), ((-1023/1000),[(3,8,9)]), ((-1023/1000),[(1,3,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation33 : Relation := .fan (1,3,5) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (4,5,7) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 1 3 4 5 7 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 4 7 1 3 5 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,3,4,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   clause12_holds S hbox hs,
   clause13_holds S hbox hs,
   clause14_holds S hbox hs,
   clause15_holds S hbox hs,
   clause16_holds S hs,
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 24, 8],⟨areaIndex (1,5,8),false,(98763/200000)⟩⟩, .regular ⟨.polynomial 1,[41, 14, 33, 30, 0],⟨areaIndex (0,3,5),true,(95853/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[31, 10, 27, 15, 2],⟨areaIndex (1,5,8),true,(13833/125000)⟩⟩, .regular ⟨.polynomial 3,[1, 27, 16, 44, 35, 33, 5],⟨areaIndex (0,3,8),true,(96227/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[13, 23, 9, 25, 11, 24, 5],⟨areaIndex (5,7,9),true,(13021/125000)⟩⟩, .regular ⟨.polynomial 5,[46, 18, 29, 3, 39, 34, 5],⟨areaIndex (0,1,8),true,(125927/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[40, 18, 10, 4, 39, 19, 6],⟨areaIndex (0,8,9),true,(104117/1000000)⟩⟩, .regular ⟨.polynomial 7,[1, 41, 31],⟨areaIndex (0,1,4),true,(311927/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 42, 24],⟨areaIndex (0,3,4),true,(282227/1000000)⟩⟩, .regular ⟨.polynomial 9,[43, 2, 13],⟨areaIndex (0,4,9),true,(290117/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[34, 7, 18],⟨areaIndex (1,4,5),true,(37083/125000)⟩⟩, .regular ⟨.polynomial 11,[25, 21, 6],⟨areaIndex (3,5,9),true,(36271/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(36271/125000)⟩, ⟨areaIndex (1,4,5),true,(37083/125000)⟩, ⟨areaIndex (0,4,9),true,(290117/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(282227/1000000)⟩, ⟨areaIndex (0,1,4),true,(311927/1000000)⟩, ⟨areaIndex (0,8,9),true,(104117/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(125927/1000000)⟩, ⟨areaIndex (5,7,9),true,(13021/125000)⟩, ⟨areaIndex (0,3,8),true,(96227/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(13833/125000)⟩, ⟨areaIndex (0,3,5),true,(95853/1000000)⟩, ⟨areaIndex (1,5,8),false,(98763/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[3],⟨areaIndex (0,1,3),false,(717773/1000000)⟩⟩, .regular ⟨.polynomial 12,[55],⟨areaIndex (0,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 13,[6],⟨areaIndex (1,3,4),false,(688073/1000000)⟩⟩, .regular ⟨.polynomial 14,[22],⟨areaIndex (3,4,9),false,(601137/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[31],⟨areaIndex (4,5,9),false,(601137/1000000)⟩⟩, .regular ⟨.polynomial 15,[35],⟨areaIndex (3,5,9),false,(601137/1000000)⟩⟩,
   .support 16 ⟨areaIndex (1,3,4), areaIndex (3,4,9), areaIndex (1,4,9), (1023/1000)⟩ [48, 2] ⟨areaIndex (1,4,9),true,(135487/1000000)⟩, .support 17 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [48, 1] ⟨areaIndex (1,5,9),true,(85767/500000)⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[23, 44, 54, 14, 7, 5],⟨areaIndex (1,3,8),false,(24473/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[24, 45, 55, 15, 61, 23],⟨areaIndex (1,5,8),false,(476773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[1, 33, 45, 50, 62, 20, 54],⟨areaIndex (0,5,7),true,(93433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[25, 31, 20, 47, 45, 28, 18],⟨areaIndex (7,8,9),true,(94527/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(94527/1000000)⟩, ⟨areaIndex (0,5,7),true,(93433/1000000)⟩, ⟨areaIndex (1,5,8),false,(476773/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(24473/40000)⟩, ⟨areaIndex (1,5,9),true,(85767/500000)⟩, ⟨areaIndex (1,4,9),true,(135487/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(601137/1000000)⟩, ⟨areaIndex (4,5,9),false,(601137/1000000)⟩, ⟨areaIndex (3,4,9),false,(601137/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(688073/1000000)⟩, ⟨areaIndex (0,3,4),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(717773/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[24, 32, 37, 40, 66, 16, 64],⟨areaIndex (0,1,8),true,(157479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[25, 33, 38, 41, 63, 60, 2],⟨areaIndex (0,7,8),true,(122687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[26, 34, 39, 42, 63, 16, 57],⟨areaIndex (0,8,9),true,(77003/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[27, 35, 40, 43, 56, 16],⟨areaIndex (1,5,8),true,(28369/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[28, 36, 41, 44, 54, 9, 8],⟨areaIndex (1,8,9),true,(112271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[29, 37, 42, 45, 13, 11],⟨areaIndex (3,8,9),false,(252707/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,1, false⟩,[14, 35, 40, 47, 72, 22, 69],⟨areaIndex (0,1,7),true,(38911/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[15, 36, 41, 48, 58, 55, 2],⟨areaIndex (1,7,8),true,(31189/250000)⟩⟩,
   .regular ⟨.polynomial 18,[1, 70, 60],⟨areaIndex (0,1,3),true,(85411/250000)⟩⟩, .regular ⟨.polynomial 19,[8, 67, 57],⟨areaIndex (0,1,4),true,(343479/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[68, 8, 40],⟨areaIndex (0,4,7),true,(308687/1000000)⟩⟩, .regular ⟨.polynomial 21,[69, 8, 39],⟨areaIndex (0,4,9),true,(170003/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(170003/500000)⟩, ⟨areaIndex (0,4,7),true,(308687/1000000)⟩, ⟨areaIndex (0,1,4),true,(343479/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(85411/250000)⟩, ⟨areaIndex (1,7,8),true,(31189/250000)⟩, ⟨areaIndex (0,1,7),true,(38911/250000)⟩,
   ⟨areaIndex (3,8,9),false,(252707/500000)⟩, ⟨areaIndex (1,8,9),true,(112271/1000000)⟩, ⟨areaIndex (1,5,8),true,(28369/250000)⟩,
   ⟨areaIndex (0,8,9),true,(77003/500000)⟩, ⟨areaIndex (0,7,8),true,(122687/1000000)⟩, ⟨areaIndex (0,1,8),true,(157479/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 22,[64, 4, 47],⟨areaIndex (1,3,8),true,(77689/250000)⟩⟩, .regular ⟨.polynomial 0,[61, 9, 45],⟨areaIndex (1,4,5),true,(74869/250000)⟩⟩,
   .regular ⟨.polynomial 23,[49, 48, 14],⟨areaIndex (3,8,9),true,(280527/1000000)⟩⟩, .regular ⟨.polynomial 1,[79, 52, 71, 68, 17],⟨areaIndex (0,3,5),true,(99279/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[69, 74, 53, 6, 3, 76, 26],⟨areaIndex (1,5,8),true,(69021/500000)⟩⟩, .regular ⟨.polynomial 25,[54, 5, 2, 77, 29, 75, 27],⟨areaIndex (5,8,9),true,(117469/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 68, 47, 9, 6, 70, 27],⟨areaIndex (0,7,9),true,(66927/500000)⟩⟩, .regular ⟨.polynomial 27,[3, 47, 56, 7, 75, 58, 26],⟨areaIndex (0,3,8),true,(111123/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[62, 66, 6, 54, 73, 49, 29],⟨areaIndex (5,7,9),true,(16801/125000)⟩⟩, .regular ⟨.polynomial 8,[1, 79, 61],⟨areaIndex (0,3,4),true,(297123/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[84, 3, 56],⟨areaIndex (0,3,9),true,(159927/500000)⟩⟩, .regular ⟨.polynomial 10,[71, 6, 55],⟨areaIndex (1,4,5),true,(162021/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(162021/500000)⟩, ⟨areaIndex (0,3,9),true,(159927/500000)⟩, ⟨areaIndex (0,3,4),true,(297123/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(16801/125000)⟩, ⟨areaIndex (0,3,8),true,(111123/1000000)⟩, ⟨areaIndex (0,7,9),true,(66927/500000)⟩,
   ⟨areaIndex (5,8,9),true,(117469/1000000)⟩, ⟨areaIndex (1,5,8),true,(69021/500000)⟩, ⟨areaIndex (0,3,5),true,(99279/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(280527/1000000)⟩, ⟨areaIndex (1,4,5),true,(74869/250000)⟩, ⟨areaIndex (1,3,8),true,(77689/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 11,[62, 58, 3],⟨areaIndex (3,5,9),true,(40051/125000)⟩⟩, .regular ⟨.polynomial 30,[57, 53, 7],⟨areaIndex (4,5,9),true,(303469/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[4],⟨areaIndex (0,1,3),false,(702877/1000000)⟩⟩, .regular ⟨.polynomial 12,[18],⟨areaIndex (0,3,4),false,(164589/250000)⟩⟩,
   .regular ⟨.polynomial 13,[18],⟨areaIndex (1,3,4),false,(656521/1000000)⟩⟩, .regular ⟨.polynomial 14,[3],⟨areaIndex (3,4,9),false,(144167/250000)⟩⟩,
   .regular ⟨.polynomial 15,[5],⟨areaIndex (3,4,5),false,(559729/1000000)⟩⟩, .support 31 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [18, 25] ⟨areaIndex (1,8,9),true,(78613/500000)⟩,
   .support 32 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [17, 35] ⟨areaIndex (1,3,9),true,(7047/62500)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[6, 85, 95, 26, 89, 16, 70],⟨areaIndex (5,7,8),true,(98959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[61, 82, 92, 33, 7, 5],⟨areaIndex (1,3,8),false,(593661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[62, 83, 93, 34, 16, 81, 64],⟨areaIndex (7,8,9),true,(9871/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(9871/100000)⟩, ⟨areaIndex (1,3,8),false,(593661/1000000)⟩, ⟨areaIndex (5,7,8),true,(98959/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(7047/62500)⟩, ⟨areaIndex (1,8,9),true,(78613/500000)⟩, ⟨areaIndex (3,4,5),false,(559729/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(144167/250000)⟩, ⟨areaIndex (1,3,4),false,(656521/1000000)⟩, ⟨areaIndex (0,3,4),false,(164589/250000)⟩,
   ⟨areaIndex (0,1,3),false,(702877/1000000)⟩, ⟨areaIndex (4,5,9),true,(303469/1000000)⟩, ⟨areaIndex (3,5,9),true,(40051/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[1, 71, 28, 88, 100, 20, 92],⟨areaIndex (0,5,7),true,(94319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[6, 69, 74, 77, 28, 27, 101],⟨areaIndex (0,1,8),true,(17593/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[7, 70, 75, 78, 100, 27, 1],⟨areaIndex (0,7,8),true,(25811/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[8, 71, 76, 79, 16, 27, 94],⟨areaIndex (0,8,9),true,(42933/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[9, 72, 77, 80, 10, 46],⟨areaIndex (3,8,9),false,(62149/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,1, false⟩,[11, 70, 75, 82, 32, 31, 104],⟨areaIndex (0,1,7),true,(86747/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[12, 71, 76, 83, 95, 18, 46],⟨areaIndex (1,5,7),true,(58887/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[13, 72, 77, 84, 30, 91, 11],⟨areaIndex (1,7,8),true,(5539/40000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 106, 96],⟨areaIndex (0,1,3),true,(179747/500000)⟩⟩, .regular ⟨.polynomial 19,[7, 103, 93],⟨areaIndex (0,1,4),true,(36193/100000)⟩⟩,
   .regular ⟨.polynomial 20,[104, 7, 76],⟨areaIndex (0,4,7),true,(63011/200000)⟩⟩, .regular ⟨.polynomial 21,[105, 7, 75],⟨areaIndex (0,4,9),true,(89433/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(89433/250000)⟩, ⟨areaIndex (0,4,7),true,(63011/200000)⟩, ⟨areaIndex (0,1,4),true,(36193/100000)⟩,
   ⟨areaIndex (0,1,3),true,(179747/500000)⟩, ⟨areaIndex (1,7,8),true,(5539/40000)⟩, ⟨areaIndex (1,5,7),true,(58887/250000)⟩,
   ⟨areaIndex (0,1,7),true,(86747/500000)⟩, ⟨areaIndex (3,8,9),false,(62149/125000)⟩, ⟨areaIndex (0,8,9),true,(42933/250000)⟩,
   ⟨areaIndex (0,7,8),true,(25811/200000)⟩, ⟨areaIndex (0,1,8),true,(17593/100000)⟩, ⟨areaIndex (0,5,7),true,(94319/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 33,[100, 5, 86],⟨areaIndex (1,3,5),true,(105387/250000)⟩⟩, .regular ⟨.polynomial 22,[101, 5, 84],⟨areaIndex (1,3,8),true,(12979/40000)⟩⟩,
   .regular ⟨.polynomial 23,[85, 84, 14],⟨areaIndex (3,8,9),true,(28471/100000)⟩⟩, .regular ⟨.polynomial 34,[83, 81, 17],⟨areaIndex (4,5,7),true,(284959/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[116, 89, 108, 3, 54],⟨areaIndex (0,3,5),true,(6273/62500)⟩⟩, .regular ⟨.polynomial 24,[4, 111, 90, 7, 3, 113, 25],⟨areaIndex (1,5,8),true,(15651/100000)⟩⟩,
   .regular ⟨.polynomial 25,[91, 6, 3, 114, 29, 112, 26],⟨areaIndex (5,8,9),true,(136013/1000000)⟩⟩, .regular ⟨.polynomial 26,[8, 22, 84, 10, 7, 107, 26],⟨areaIndex (0,7,9),true,(155707/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 23, 85, 7, 30, 108, 27],⟨areaIndex (5,7,9),true,(75821/500000)⟩⟩, .regular ⟨.polynomial 27,[4, 85, 94, 9, 113, 96, 64],⟨areaIndex (0,3,8),true,(57017/500000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 116, 98],⟨areaIndex (0,3,4),true,(150017/500000)⟩⟩, .regular ⟨.polynomial 29,[121, 3, 93],⟨areaIndex (0,3,9),true,(341707/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(341707/1000000)⟩, ⟨areaIndex (0,3,4),true,(150017/500000)⟩, ⟨areaIndex (0,3,8),true,(57017/500000)⟩,
   ⟨areaIndex (5,7,9),true,(75821/500000)⟩, ⟨areaIndex (0,7,9),true,(155707/1000000)⟩, ⟨areaIndex (5,8,9),true,(136013/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(15651/100000)⟩, ⟨areaIndex (0,3,5),true,(6273/62500)⟩, ⟨areaIndex (4,5,7),true,(284959/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(28471/100000)⟩, ⟨areaIndex (1,3,8),true,(12979/40000)⟩, ⟨areaIndex (1,3,5),true,(105387/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 10,[108, 6, 92],⟨areaIndex (1,4,5),true,(34251/100000)⟩⟩, .regular ⟨.polynomial 11,[99, 95, 4],⟨areaIndex (3,5,9),true,(168821/500000)⟩⟩,
   .regular ⟨.polynomial 30,[94, 90, 7],⟨areaIndex (4,5,9),true,(322013/1000000)⟩⟩, .regular ⟨.polynomial 12,[4],⟨areaIndex (0,1,3),false,(349983/500000)⟩⟩,
   .regular ⟨.polynomial 12,[19],⟨areaIndex (0,3,4),false,(320253/500000)⟩⟩, .regular ⟨.polynomial 13,[19],⟨areaIndex (1,3,4),false,(63807/100000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (3,4,9),false,(139531/250000)⟩⟩, .regular ⟨.polynomial 15,[5],⟨areaIndex (3,4,5),false,(108499/200000)⟩⟩,
   .support 17 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [19, 74] ⟨areaIndex (1,5,9),true,(173837/1000000)⟩, .support 31 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [19, 28] ⟨areaIndex (1,8,9),true,(6671/40000)⟩,
   .support 32 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [19, 35] ⟨areaIndex (1,3,9),true,(1867/15625)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[7, 123, 133, 29, 127, 17, 108],⟨areaIndex (5,7,8),true,(50719/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(50719/500000)⟩, ⟨areaIndex (1,3,9),true,(1867/15625)⟩, ⟨areaIndex (1,8,9),true,(6671/40000)⟩,
   ⟨areaIndex (1,5,9),true,(173837/1000000)⟩, ⟨areaIndex (3,4,5),false,(108499/200000)⟩, ⟨areaIndex (3,4,9),false,(139531/250000)⟩,
   ⟨areaIndex (1,3,4),false,(63807/100000)⟩, ⟨areaIndex (0,3,4),false,(320253/500000)⟩, ⟨areaIndex (0,1,3),false,(349983/500000)⟩,
   ⟨areaIndex (4,5,9),true,(322013/1000000)⟩, ⟨areaIndex (3,5,9),true,(168821/500000)⟩, ⟨areaIndex (1,4,5),true,(34251/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[99, 120, 130, 34, 8, 6],⟨areaIndex (1,3,8),false,(292881/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[100, 121, 131, 35, 17, 119, 102],⟨areaIndex (7,8,9),true,(25441/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[1, 109, 30, 126, 138, 21, 130],⟨areaIndex (0,5,7),true,(94741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[7, 107, 112, 115, 30, 29, 139],⟨areaIndex (0,1,8),true,(184787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[8, 108, 113, 116, 138, 29, 1],⟨areaIndex (0,7,8),true,(26273/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[9, 109, 114, 117, 17, 29, 132],⟨areaIndex (0,8,9),true,(90509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[10, 110, 115, 118, 11, 84],⟨areaIndex (3,8,9),false,(490711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,1, false⟩,[12, 108, 113, 120, 34, 33, 142],⟨areaIndex (0,1,7),true,(182217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[13, 109, 114, 121, 31, 19, 11],⟨areaIndex (1,5,7),true,(121609/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[14, 110, 115, 122, 31, 129, 11],⟨areaIndex (1,7,8),true,(143863/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 144, 134],⟨areaIndex (0,1,3),true,(368217/1000000)⟩⟩, .regular ⟨.polynomial 19,[7, 141, 131],⟨areaIndex (0,1,4),true,(370787/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(370787/1000000)⟩, ⟨areaIndex (0,1,3),true,(368217/1000000)⟩, ⟨areaIndex (1,7,8),true,(143863/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(121609/500000)⟩, ⟨areaIndex (0,1,7),true,(182217/1000000)⟩, ⟨areaIndex (3,8,9),false,(490711/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(90509/500000)⟩, ⟨areaIndex (0,7,8),true,(26273/200000)⟩, ⟨areaIndex (0,1,8),true,(184787/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(94741/1000000)⟩, ⟨areaIndex (7,8,9),true,(25441/250000)⟩, ⟨areaIndex (1,3,8),false,(292881/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 20,[142, 7, 114],⟨areaIndex (0,4,7),true,(63473/200000)⟩⟩, .regular ⟨.polynomial 21,[143, 7, 113],⟨areaIndex (0,4,9),true,(183509/500000)⟩⟩,
   .regular ⟨.polynomial 33,[138, 5, 124],⟨areaIndex (1,3,5),true,(214609/500000)⟩⟩, .regular ⟨.polynomial 22,[139, 5, 122],⟨areaIndex (1,3,8),true,(329863/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[123, 122, 14],⟨areaIndex (3,8,9),true,(71941/250000)⟩⟩, .regular ⟨.polynomial 34,[121, 119, 17],⟨areaIndex (4,5,7),true,(143719/500000)⟩⟩,
   .regular ⟨.polynomial 1,[154, 127, 146, 3, 92],⟨areaIndex (0,3,5),true,(12733/125000)⟩⟩, .regular ⟨.polynomial 24,[4, 149, 128, 7, 3, 151, 26],⟨areaIndex (1,5,8),true,(82027/500000)⟩⟩,
   .regular ⟨.polynomial 25,[129, 6, 3, 152, 30, 150, 27],⟨areaIndex (5,8,9),true,(144097/1000000)⟩⟩, .regular ⟨.polynomial 26,[8, 22, 122, 10, 7, 145, 27],⟨areaIndex (0,7,9),true,(166593/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 23, 123, 7, 31, 146, 28],⟨areaIndex (5,7,9),true,(4083/25000)⟩⟩, .regular ⟨.polynomial 36,[8, 124, 26, 136, 24, 5, 101],⟨areaIndex (1,4,7),true,(15043/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(15043/100000)⟩, ⟨areaIndex (5,7,9),true,(4083/25000)⟩, ⟨areaIndex (0,7,9),true,(166593/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(144097/1000000)⟩, ⟨areaIndex (1,5,8),true,(82027/500000)⟩, ⟨areaIndex (0,3,5),true,(12733/125000)⟩,
   ⟨areaIndex (4,5,7),true,(143719/500000)⟩, ⟨areaIndex (3,8,9),true,(71941/250000)⟩, ⟨areaIndex (1,3,8),true,(329863/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(214609/500000)⟩, ⟨areaIndex (0,4,9),true,(183509/500000)⟩, ⟨areaIndex (0,4,7),true,(63473/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 27,[5, 124, 133, 10, 152, 135, 103],⟨areaIndex (0,3,8),true,(57851/500000)⟩⟩, .regular ⟨.polynomial 8,[0, 155, 137],⟨areaIndex (0,3,4),true,(150851/500000)⟩⟩,
   .regular ⟨.polynomial 29,[160, 4, 132],⟨areaIndex (0,3,9),true,(352593/1000000)⟩⟩, .regular ⟨.polynomial 37,[151, 3, 140],⟨areaIndex (1,3,4),true,(33643/100000)⟩⟩,
   .regular ⟨.polynomial 10,[148, 8, 132],⟨areaIndex (1,4,5),true,(175027/500000)⟩⟩, .regular ⟨.polynomial 11,[139, 135, 6],⟨areaIndex (3,5,9),true,(8733/25000)⟩⟩,
   .regular ⟨.polynomial 30,[134, 130, 9],⟨areaIndex (4,5,9),true,(330097/1000000)⟩⟩, .regular ⟨.polynomial 12,[5],⟨areaIndex (0,1,3),false,(349149/500000)⟩⟩,
   .regular ⟨.polynomial 12,[21],⟨areaIndex (0,3,4),false,(631783/1000000)⟩⟩, .regular ⟨.polynomial 13,[5],⟨areaIndex (0,1,4),false,(66357/100000)⟩⟩,
   .regular ⟨.polynomial 13,[22],⟨areaIndex (1,3,4),false,(629213/1000000)⟩⟩, .regular ⟨.polynomial 14,[4],⟨areaIndex (3,4,9),false,(13751/25000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(13751/25000)⟩, ⟨areaIndex (1,3,4),false,(629213/1000000)⟩, ⟨areaIndex (0,1,4),false,(66357/100000)⟩,
   ⟨areaIndex (0,3,4),false,(631783/1000000)⟩, ⟨areaIndex (0,1,3),false,(349149/500000)⟩, ⟨areaIndex (4,5,9),true,(330097/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(8733/25000)⟩, ⟨areaIndex (1,4,5),true,(175027/500000)⟩, ⟨areaIndex (1,3,4),true,(33643/100000)⟩,
   ⟨areaIndex (0,3,9),true,(352593/1000000)⟩, ⟨areaIndex (0,3,4),true,(150851/500000)⟩, ⟨areaIndex (0,3,8),true,(57851/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 15,[6],⟨areaIndex (3,4,5),false,(530817/1000000)⟩⟩, .support 17 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [22, 115] ⟨areaIndex (1,5,9),true,(177/1000)⟩,
   .support 31 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [22, 31] ⟨areaIndex (1,8,9),true,(85817/500000)⟩, .support 32 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [22, 38] ⟨areaIndex (1,3,9),true,(7687/62500)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[8, 164, 174, 32, 168, 20, 149],⟨areaIndex (5,7,8),true,(102463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[7, 161, 171, 37, 9, 6],⟨areaIndex (1,3,8),false,(581193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,5,9, true⟩,[8, 162, 172, 38, 169, 4, 121],⟨areaIndex (5,8,9),false,(394797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[9, 163, 173, 39, 21, 161, 144],⟨areaIndex (7,8,9),true,(51657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[2, 151, 34, 168, 180, 25, 172],⟨areaIndex (0,5,7),true,(47597/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[8, 149, 154, 157, 34, 33, 181],⟨areaIndex (0,1,8),true,(189887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[9, 150, 155, 158, 180, 33, 1],⟨areaIndex (0,7,8),true,(132693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[10, 151, 156, 159, 20, 33, 174],⟨areaIndex (0,8,9),true,(186489/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(186489/1000000)⟩, ⟨areaIndex (0,7,8),true,(132693/1000000)⟩, ⟨areaIndex (0,1,8),true,(189887/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(47597/500000)⟩, ⟨areaIndex (7,8,9),true,(51657/500000)⟩, ⟨areaIndex (5,8,9),false,(394797/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(581193/1000000)⟩, ⟨areaIndex (5,7,8),true,(102463/1000000)⟩, ⟨areaIndex (1,3,9),true,(7687/62500)⟩,
   ⟨areaIndex (1,8,9),true,(85817/500000)⟩, ⟨areaIndex (1,5,9),true,(177/1000)⟩, ⟨areaIndex (3,4,5),false,(530817/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[11, 152, 157, 160, 12, 126],⟨areaIndex (3,8,9),false,(97373/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,1, false⟩,[13, 150, 155, 162, 38, 37, 184],⟨areaIndex (0,1,7),true,(186501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[14, 151, 156, 163, 35, 21, 12],⟨areaIndex (1,5,7),true,(31113/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[15, 152, 157, 164, 35, 171, 12],⟨areaIndex (1,7,8),true,(146343/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 186, 176],⟨areaIndex (0,1,3),true,(372501/1000000)⟩⟩, .regular ⟨.polynomial 19,[7, 183, 173],⟨areaIndex (0,1,4),true,(375887/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[184, 7, 156],⟨areaIndex (0,4,7),true,(318693/1000000)⟩⟩, .regular ⟨.polynomial 21,[185, 7, 155],⟨areaIndex (0,4,9),true,(372489/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[180, 5, 166],⟨areaIndex (1,3,5),true,(54363/125000)⟩⟩, .regular ⟨.polynomial 22,[181, 5, 164],⟨areaIndex (1,3,8),true,(332343/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[165, 164, 14],⟨areaIndex (3,8,9),true,(144657/500000)⟩⟩, .regular ⟨.polynomial 34,[163, 161, 18],⟨areaIndex (4,5,7),true,(288463/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(288463/1000000)⟩, ⟨areaIndex (3,8,9),true,(144657/500000)⟩, ⟨areaIndex (1,3,8),true,(332343/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(54363/125000)⟩, ⟨areaIndex (0,4,9),true,(372489/1000000)⟩, ⟨areaIndex (0,4,7),true,(318693/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(375887/1000000)⟩, ⟨areaIndex (0,1,3),true,(372501/1000000)⟩, ⟨areaIndex (1,7,8),true,(146343/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(31113/125000)⟩, ⟨areaIndex (0,1,7),true,(186501/1000000)⟩, ⟨areaIndex (3,8,9),false,(97373/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 38,[188, 30, 187, 169, 17],⟨areaIndex (0,3,5),true,(52097/500000)⟩⟩, .regular ⟨.polynomial 24,[4, 191, 170, 7, 3, 193, 28],⟨areaIndex (1,5,8),true,(10517/62500)⟩⟩,
   .regular ⟨.polynomial 25,[171, 6, 3, 194, 32, 192, 29],⟨areaIndex (5,8,9),true,(148839/1000000)⟩⟩, .regular ⟨.polynomial 26,[8, 23, 164, 10, 7, 187, 28],⟨areaIndex (0,7,9),true,(172407/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 24, 165, 7, 33, 188, 29],⟨areaIndex (5,7,9),true,(33891/200000)⟩⟩, .regular ⟨.polynomial 36,[8, 166, 27, 178, 25, 5, 143],⟨areaIndex (1,4,7),true,(38421/250000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 166, 175, 10, 194, 177, 145],⟨areaIndex (0,3,8),true,(116909/1000000)⟩⟩, .regular ⟨.polynomial 8,[0, 197, 179],⟨areaIndex (0,3,4),true,(302909/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[202, 4, 174],⟨areaIndex (0,3,9),true,(358407/1000000)⟩⟩, .regular ⟨.polynomial 37,[193, 3, 182],⟨areaIndex (1,3,4),true,(84921/250000)⟩⟩,
   .regular ⟨.polynomial 10,[190, 8, 174],⟨areaIndex (1,4,5),true,(11071/31250)⟩⟩, .regular ⟨.polynomial 11,[181, 177, 6],⟨areaIndex (3,5,9),true,(71091/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(71091/200000)⟩, ⟨areaIndex (1,4,5),true,(11071/31250)⟩, ⟨areaIndex (1,3,4),true,(84921/250000)⟩,
   ⟨areaIndex (0,3,9),true,(358407/1000000)⟩, ⟨areaIndex (0,3,4),true,(302909/1000000)⟩, ⟨areaIndex (0,3,8),true,(116909/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(38421/250000)⟩, ⟨areaIndex (5,7,9),true,(33891/200000)⟩, ⟨areaIndex (0,7,9),true,(172407/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(148839/1000000)⟩, ⟨areaIndex (1,5,8),true,(10517/62500)⟩, ⟨areaIndex (0,3,5),true,(52097/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 30,[176, 172, 9],⟨areaIndex (4,5,9),true,(334839/1000000)⟩⟩, .regular ⟨.polynomial 12,[5],⟨areaIndex (0,1,3),false,(697091/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[21],⟨areaIndex (0,3,4),false,(627499/1000000)⟩⟩, .regular ⟨.polynomial 13,[5],⟨areaIndex (0,1,4),false,(165079/250000)⟩⟩,
   .regular ⟨.polynomial 13,[22],⟨areaIndex (1,3,4),false,(624113/1000000)⟩⟩, .regular ⟨.polynomial 14,[4],⟨areaIndex (3,4,9),false,(272649/500000)⟩⟩,
   .regular ⟨.polynomial 15,[6],⟨areaIndex (3,4,5),false,(262341/500000)⟩⟩, .support 17 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [22, 157] ⟨areaIndex (1,5,9),true,(11209/62500)⟩,
   .support 31 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [22, 31] ⟨areaIndex (1,8,9),true,(87087/500000)⟩, .support 32 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [22, 39] ⟨areaIndex (1,3,9),true,(124947/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[8, 206, 216, 32, 210, 20, 191],⟨areaIndex (5,7,8),true,(51521/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[7, 203, 213, 37, 9, 6],⟨areaIndex (1,3,8),false,(288963/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(288963/500000)⟩, ⟨areaIndex (5,7,8),true,(51521/500000)⟩, ⟨areaIndex (1,3,9),true,(124947/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(87087/500000)⟩, ⟨areaIndex (1,5,9),true,(11209/62500)⟩, ⟨areaIndex (3,4,5),false,(262341/500000)⟩,
   ⟨areaIndex (3,4,9),false,(272649/500000)⟩, ⟨areaIndex (1,3,4),false,(624113/1000000)⟩, ⟨areaIndex (0,1,4),false,(165079/250000)⟩,
   ⟨areaIndex (0,3,4),false,(627499/1000000)⟩, ⟨areaIndex (0,1,3),false,(697091/1000000)⟩, ⟨areaIndex (4,5,9),true,(334839/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,5,9, true⟩,[8, 204, 214, 38, 211, 4, 163],⟨areaIndex (5,8,9),false,(7869/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[9, 205, 215, 39, 21, 203, 186],⟨areaIndex (7,8,9),true,(104183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[2, 193, 34, 210, 222, 25, 214],⟨areaIndex (0,5,7),true,(47917/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[8, 191, 196, 199, 34, 33, 223],⟨areaIndex (0,1,8),true,(192683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[9, 192, 197, 200, 222, 33, 1],⟨areaIndex (0,7,8),true,(66753/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[10, 193, 198, 201, 20, 33, 216],⟨areaIndex (0,8,9),true,(94791/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[11, 194, 199, 202, 12, 168],⟨areaIndex (3,8,9),false,(30293/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,1, false⟩,[13, 192, 197, 204, 38, 37, 226],⟨areaIndex (0,1,7),true,(94457/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[14, 193, 198, 205, 35, 21, 12],⟨areaIndex (1,5,7),true,(252763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[15, 194, 199, 206, 35, 213, 12],⟨areaIndex (1,7,8),true,(147663/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 228, 218],⟨areaIndex (0,1,3),true,(187457/500000)⟩⟩, .regular ⟨.polynomial 19,[7, 225, 215],⟨areaIndex (0,1,4),true,(378683/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(378683/1000000)⟩, ⟨areaIndex (0,1,3),true,(187457/500000)⟩, ⟨areaIndex (1,7,8),true,(147663/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(252763/1000000)⟩, ⟨areaIndex (0,1,7),true,(94457/500000)⟩, ⟨areaIndex (3,8,9),false,(30293/62500)⟩,
   ⟨areaIndex (0,8,9),true,(94791/500000)⟩, ⟨areaIndex (0,7,8),true,(66753/500000)⟩, ⟨areaIndex (0,1,8),true,(192683/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(47917/500000)⟩, ⟨areaIndex (7,8,9),true,(104183/1000000)⟩, ⟨areaIndex (5,8,9),false,(7869/20000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 20,[226, 7, 198],⟨areaIndex (0,4,7),true,(159753/500000)⟩⟩, .regular ⟨.polynomial 21,[227, 7, 197],⟨areaIndex (0,4,9),true,(187791/500000)⟩⟩,
   .regular ⟨.polynomial 33,[222, 5, 208],⟨areaIndex (1,3,5),true,(438763/1000000)⟩⟩, .regular ⟨.polynomial 22,[223, 5, 206],⟨areaIndex (1,3,8),true,(333663/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[207, 206, 14],⟨areaIndex (3,8,9),true,(290183/1000000)⟩⟩, .regular ⟨.polynomial 34,[205, 203, 18],⟨areaIndex (4,5,7),true,(144521/500000)⟩⟩,
   .regular ⟨.polynomial 38,[230, 30, 229, 211, 17],⟨areaIndex (0,3,5),true,(106001/1000000)⟩⟩, .regular ⟨.polynomial 24,[4, 233, 212, 7, 3, 235, 28],⟨areaIndex (1,5,8),true,(85301/500000)⟩⟩,
   .regular ⟨.polynomial 25,[213, 6, 3, 236, 32, 234, 29],⟨areaIndex (5,8,9),true,(18919/125000)⟩⟩, .regular ⟨.polynomial 26,[8, 23, 206, 10, 7, 229, 28],⟨areaIndex (0,7,9),true,(175797/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 24, 207, 7, 33, 230, 29],⟨areaIndex (5,7,9),true,(173141/1000000)⟩⟩, .regular ⟨.polynomial 36,[8, 208, 27, 220, 25, 5, 185],⟨areaIndex (1,4,7),true,(155703/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(155703/1000000)⟩, ⟨areaIndex (5,7,9),true,(173141/1000000)⟩, ⟨areaIndex (0,7,9),true,(175797/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(18919/125000)⟩, ⟨areaIndex (1,5,8),true,(85301/500000)⟩, ⟨areaIndex (0,3,5),true,(106001/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(144521/500000)⟩, ⟨areaIndex (3,8,9),true,(290183/1000000)⟩, ⟨areaIndex (1,3,8),true,(333663/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(438763/1000000)⟩, ⟨areaIndex (0,4,9),true,(187791/500000)⟩, ⟨areaIndex (0,4,7),true,(159753/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 27,[5, 208, 217, 10, 236, 219, 187],⟨areaIndex (0,3,8),true,(117667/1000000)⟩⟩, .regular ⟨.polynomial 8,[0, 239, 221],⟨areaIndex (0,3,4),true,(303667/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[244, 4, 216],⟨areaIndex (0,3,9),true,(361797/1000000)⟩⟩, .regular ⟨.polynomial 37,[235, 3, 224],⟨areaIndex (1,3,4),true,(341703/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[232, 8, 216],⟨areaIndex (1,4,5),true,(178301/500000)⟩⟩, .regular ⟨.polynomial 11,[223, 219, 6],⟨areaIndex (3,5,9),true,(359141/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[218, 214, 9],⟨areaIndex (4,5,9),true,(42169/125000)⟩⟩, .regular ⟨.polynomial 12,[5],⟨areaIndex (0,1,3),false,(696333/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[21],⟨areaIndex (0,3,4),false,(312543/500000)⟩⟩, .regular ⟨.polynomial 13,[5],⟨areaIndex (0,1,4),false,(658297/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[22],⟨areaIndex (1,3,4),false,(621317/1000000)⟩⟩, .regular ⟨.polynomial 14,[4],⟨areaIndex (3,4,9),false,(108557/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(108557/200000)⟩, ⟨areaIndex (1,3,4),false,(621317/1000000)⟩, ⟨areaIndex (0,1,4),false,(658297/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(312543/500000)⟩, ⟨areaIndex (0,1,3),false,(696333/1000000)⟩, ⟨areaIndex (4,5,9),true,(42169/125000)⟩,
   ⟨areaIndex (3,5,9),true,(359141/1000000)⟩, ⟨areaIndex (1,4,5),true,(178301/500000)⟩, ⟨areaIndex (1,3,4),true,(341703/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(361797/1000000)⟩, ⟨areaIndex (0,3,4),true,(303667/1000000)⟩, ⟨areaIndex (0,3,8),true,(117667/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 15,[6],⟨areaIndex (3,4,5),false,(130249/250000)⟩⟩, .support 17 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [22, 199] ⟨areaIndex (1,5,9),true,(22617/125000)⟩,
   .support 31 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [22, 31] ⟨areaIndex (1,8,9),true,(21947/125000)⟩, .support 32 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [22, 39] ⟨areaIndex (1,3,9),true,(126249/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[8, 248, 258, 32, 252, 20, 233],⟨areaIndex (5,7,8),true,(25841/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[7, 245, 255, 37, 9, 6],⟨areaIndex (1,3,8),false,(576003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,5,9, true⟩,[8, 246, 256, 38, 253, 4, 205],⟨areaIndex (5,8,9),false,(98147/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[9, 247, 257, 39, 21, 245, 228],⟨areaIndex (7,8,9),true,(104697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[2, 235, 34, 252, 264, 25, 256],⟨areaIndex (0,5,7),true,(24083/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[8, 233, 238, 241, 34, 33, 265],⟨areaIndex (0,1,8),true,(97159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[9, 234, 239, 242, 264, 33, 1],⟨areaIndex (0,7,8),true,(134027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[10, 235, 240, 243, 20, 33, 258],⟨areaIndex (0,8,9),true,(191423/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(191423/1000000)⟩, ⟨areaIndex (0,7,8),true,(134027/1000000)⟩, ⟨areaIndex (0,1,8),true,(97159/500000)⟩,
   ⟨areaIndex (0,5,7),true,(24083/250000)⟩, ⟨areaIndex (7,8,9),true,(104697/1000000)⟩, ⟨areaIndex (5,8,9),false,(98147/250000)⟩,
   ⟨areaIndex (1,3,8),false,(576003/1000000)⟩, ⟨areaIndex (5,7,8),true,(25841/250000)⟩, ⟨areaIndex (1,3,9),true,(126249/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(21947/125000)⟩, ⟨areaIndex (1,5,9),true,(22617/125000)⟩, ⟨areaIndex (3,4,5),false,(130249/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[11, 236, 241, 244, 12, 210],⟨areaIndex (3,8,9),false,(60427/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,1, false⟩,[13, 234, 239, 246, 38, 37, 268],⟨areaIndex (0,1,7),true,(190251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[14, 235, 240, 247, 35, 21, 12],⟨areaIndex (1,5,7),true,(25521/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[15, 236, 241, 248, 35, 255, 12],⟨areaIndex (1,7,8),true,(148383/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 270, 260],⟨areaIndex (0,1,3),true,(376251/1000000)⟩⟩, .regular ⟨.polynomial 19,[7, 267, 257],⟨areaIndex (0,1,4),true,(190159/500000)⟩⟩,
   .regular ⟨.polynomial 20,[268, 7, 240],⟨areaIndex (0,4,7),true,(320027/1000000)⟩⟩, .regular ⟨.polynomial 21,[269, 7, 239],⟨areaIndex (0,4,9),true,(377423/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[264, 5, 250],⟨areaIndex (1,3,5),true,(44121/100000)⟩⟩, .regular ⟨.polynomial 22,[265, 5, 248],⟨areaIndex (1,3,8),true,(334383/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[249, 248, 14],⟨areaIndex (3,8,9),true,(290697/1000000)⟩⟩, .regular ⟨.polynomial 34,[247, 245, 18],⟨areaIndex (4,5,7),true,(72341/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(72341/250000)⟩, ⟨areaIndex (3,8,9),true,(290697/1000000)⟩, ⟨areaIndex (1,3,8),true,(334383/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(44121/100000)⟩, ⟨areaIndex (0,4,9),true,(377423/1000000)⟩, ⟨areaIndex (0,4,7),true,(320027/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(190159/500000)⟩, ⟨areaIndex (0,1,3),true,(376251/1000000)⟩, ⟨areaIndex (1,7,8),true,(148383/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(25521/100000)⟩, ⟨areaIndex (0,1,7),true,(190251/1000000)⟩, ⟨areaIndex (3,8,9),false,(60427/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 38,[272, 30, 271, 253, 17],⟨areaIndex (0,3,5),true,(107107/1000000)⟩⟩, .regular ⟨.polynomial 24,[4, 275, 254, 7, 3, 277, 28],⟨areaIndex (1,5,8),true,(6879/40000)⟩⟩,
   .regular ⟨.polynomial 25,[255, 6, 3, 278, 32, 276, 29],⟨areaIndex (5,8,9),true,(30567/200000)⟩⟩, .regular ⟨.polynomial 26,[8, 23, 248, 10, 7, 271, 28],⟨areaIndex (0,7,9),true,(177839/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 24, 249, 7, 33, 272, 29],⟨areaIndex (5,7,9),true,(87667/500000)⟩⟩, .regular ⟨.polynomial 36,[8, 250, 27, 262, 25, 5, 227],⟨areaIndex (1,4,7),true,(157021/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 250, 259, 10, 278, 261, 229],⟨areaIndex (0,3,8),true,(118123/1000000)⟩⟩, .regular ⟨.polynomial 8,[0, 281, 263],⟨areaIndex (0,3,4),true,(304123/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[286, 4, 258],⟨areaIndex (0,3,9),true,(363839/1000000)⟩⟩, .regular ⟨.polynomial 37,[277, 3, 266],⟨areaIndex (1,3,4),true,(343021/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[274, 8, 258],⟨areaIndex (1,4,5),true,(14319/40000)⟩⟩, .regular ⟨.polynomial 11,[265, 261, 6],⟨areaIndex (3,5,9),true,(180667/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(180667/500000)⟩, ⟨areaIndex (1,4,5),true,(14319/40000)⟩, ⟨areaIndex (1,3,4),true,(343021/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(363839/1000000)⟩, ⟨areaIndex (0,3,4),true,(304123/1000000)⟩, ⟨areaIndex (0,3,8),true,(118123/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(157021/1000000)⟩, ⟨areaIndex (5,7,9),true,(87667/500000)⟩, ⟨areaIndex (0,7,9),true,(177839/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(30567/200000)⟩, ⟨areaIndex (1,5,8),true,(6879/40000)⟩, ⟨areaIndex (0,3,5),true,(107107/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 30,[260, 256, 9],⟨areaIndex (4,5,9),true,(67767/200000)⟩⟩, .regular ⟨.polynomial 12,[5],⟨areaIndex (0,1,3),false,(695877/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[21],⟨areaIndex (0,3,4),false,(623749/1000000)⟩⟩, .regular ⟨.polynomial 13,[5],⟨areaIndex (0,1,4),false,(656979/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[22],⟨areaIndex (1,3,4),false,(309841/500000)⟩⟩, .regular ⟨.polynomial 14,[4],⟨areaIndex (3,4,9),false,(270651/500000)⟩⟩,
   .regular ⟨.polynomial 15,[6],⟨areaIndex (3,4,5),false,(518803/1000000)⟩⟩, .support 17 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [22, 241] ⟨areaIndex (1,5,9),true,(36389/200000)⟩,
   .support 31 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [22, 31] ⟨areaIndex (1,8,9),true,(176371/1000000)⟩, .support 32 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [22, 39] ⟨areaIndex (1,3,9),true,(127019/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[8, 290, 300, 32, 294, 20, 275],⟨areaIndex (5,7,8),true,(51777/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[7, 287, 297, 37, 9, 6],⟨areaIndex (1,3,8),false,(114967/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(114967/200000)⟩, ⟨areaIndex (5,7,8),true,(51777/500000)⟩, ⟨areaIndex (1,3,9),true,(127019/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(176371/1000000)⟩, ⟨areaIndex (1,5,9),true,(36389/200000)⟩, ⟨areaIndex (3,4,5),false,(518803/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(270651/500000)⟩, ⟨areaIndex (1,3,4),false,(309841/500000)⟩, ⟨areaIndex (0,1,4),false,(656979/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(623749/1000000)⟩, ⟨areaIndex (0,1,3),false,(695877/1000000)⟩, ⟨areaIndex (4,5,9),true,(67767/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,5,9, true⟩,[8, 288, 298, 38, 295, 4, 247],⟨areaIndex (5,8,9),false,(392027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[9, 289, 299, 39, 21, 287, 270],⟨areaIndex (7,8,9),true,(105009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[2, 277, 34, 294, 306, 25, 298],⟨areaIndex (0,5,7),true,(96641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[8, 275, 280, 283, 34, 33, 307],⟨areaIndex (0,1,8),true,(195279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[9, 276, 281, 284, 306, 33, 1],⟨areaIndex (0,7,8),true,(134349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[10, 277, 282, 285, 20, 33, 300],⟨areaIndex (0,8,9),true,(38507/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[11, 278, 283, 286, 12, 252],⟨areaIndex (3,8,9),false,(120663/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,1, false⟩,[13, 276, 281, 288, 38, 37, 310],⟨areaIndex (0,1,7),true,(47757/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[14, 277, 282, 289, 35, 21, 12],⟨areaIndex (1,5,7),true,(64183/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[15, 278, 283, 290, 35, 297, 12],⟨areaIndex (1,7,8),true,(29759/200000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 312, 302],⟨areaIndex (0,1,3),true,(94257/250000)⟩⟩, .regular ⟨.polynomial 19,[7, 309, 299],⟨areaIndex (0,1,4),true,(381279/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(381279/1000000)⟩, ⟨areaIndex (0,1,3),true,(94257/250000)⟩, ⟨areaIndex (1,7,8),true,(29759/200000)⟩,
   ⟨areaIndex (1,5,7),true,(64183/250000)⟩, ⟨areaIndex (0,1,7),true,(47757/250000)⟩, ⟨areaIndex (3,8,9),false,(120663/250000)⟩,
   ⟨areaIndex (0,8,9),true,(38507/200000)⟩, ⟨areaIndex (0,7,8),true,(134349/1000000)⟩, ⟨areaIndex (0,1,8),true,(195279/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(96641/1000000)⟩, ⟨areaIndex (7,8,9),true,(105009/1000000)⟩, ⟨areaIndex (5,8,9),false,(392027/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 20,[310, 7, 282],⟨areaIndex (0,4,7),true,(320349/1000000)⟩⟩, .regular ⟨.polynomial 21,[311, 7, 281],⟨areaIndex (0,4,9),true,(75707/200000)⟩⟩,
   .regular ⟨.polynomial 33,[306, 5, 292],⟨areaIndex (1,3,5),true,(110683/250000)⟩⟩, .regular ⟨.polynomial 22,[307, 5, 290],⟨areaIndex (1,3,8),true,(66959/200000)⟩⟩,
   .regular ⟨.polynomial 23,[291, 290, 14],⟨areaIndex (3,8,9),true,(291009/1000000)⟩⟩, .regular ⟨.polynomial 34,[289, 287, 18],⟨areaIndex (4,5,7),true,(144777/500000)⟩⟩,
   .regular ⟨.polynomial 38,[314, 30, 313, 295, 17],⟨areaIndex (0,3,5),true,(5389/50000)⟩⟩, .regular ⟨.polynomial 24,[4, 317, 296, 7, 3, 319, 28],⟨areaIndex (1,5,8),true,(21597/125000)⟩⟩,
   .regular ⟨.polynomial 25,[297, 6, 3, 320, 32, 318, 29],⟨areaIndex (5,8,9),true,(76851/500000)⟩⟩, .regular ⟨.polynomial 26,[8, 23, 290, 10, 7, 313, 28],⟨areaIndex (0,7,9),true,(35811/200000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 24, 291, 7, 33, 314, 29],⟨areaIndex (5,7,9),true,(88323/500000)⟩⟩, .regular ⟨.polynomial 36,[8, 292, 27, 304, 25, 5, 269],⟨areaIndex (1,4,7),true,(157823/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(157823/1000000)⟩, ⟨areaIndex (5,7,9),true,(88323/500000)⟩, ⟨areaIndex (0,7,9),true,(35811/200000)⟩,
   ⟨areaIndex (5,8,9),true,(76851/500000)⟩, ⟨areaIndex (1,5,8),true,(21597/125000)⟩, ⟨areaIndex (0,3,5),true,(5389/50000)⟩,
   ⟨areaIndex (4,5,7),true,(144777/500000)⟩, ⟨areaIndex (3,8,9),true,(291009/1000000)⟩, ⟨areaIndex (1,3,8),true,(66959/200000)⟩,
   ⟨areaIndex (1,3,5),true,(110683/250000)⟩, ⟨areaIndex (0,4,9),true,(75707/200000)⟩, ⟨areaIndex (0,4,7),true,(320349/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 27,[5, 292, 301, 10, 320, 303, 271],⟨areaIndex (0,3,8),true,(118399/1000000)⟩⟩, .regular ⟨.polynomial 8,[0, 323, 305],⟨areaIndex (0,3,4),true,(304399/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[328, 4, 300],⟨areaIndex (0,3,9),true,(73011/200000)⟩⟩, .regular ⟨.polynomial 37,[319, 3, 308],⟨areaIndex (1,3,4),true,(343823/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[316, 8, 300],⟨areaIndex (1,4,5),true,(44847/125000)⟩⟩, .regular ⟨.polynomial 11,[307, 303, 6],⟨areaIndex (3,5,9),true,(181323/500000)⟩⟩,
   .regular ⟨.polynomial 30,[302, 298, 9],⟨areaIndex (4,5,9),true,(169851/500000)⟩⟩, .regular ⟨.polynomial 12,[5],⟨areaIndex (0,1,3),false,(695601/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[21],⟨areaIndex (0,3,4),false,(155743/250000)⟩⟩, .regular ⟨.polynomial 13,[5],⟨areaIndex (0,1,4),false,(656177/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[22],⟨areaIndex (1,3,4),false,(618721/1000000)⟩⟩, .regular ⟨.polynomial 14,[4],⟨areaIndex (3,4,9),false,(108087/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(108087/200000)⟩, ⟨areaIndex (1,3,4),false,(618721/1000000)⟩, ⟨areaIndex (0,1,4),false,(656177/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(155743/250000)⟩, ⟨areaIndex (0,1,3),false,(695601/1000000)⟩, ⟨areaIndex (4,5,9),true,(169851/500000)⟩,
   ⟨areaIndex (3,5,9),true,(181323/500000)⟩, ⟨areaIndex (1,4,5),true,(44847/125000)⟩, ⟨areaIndex (1,3,4),true,(343823/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(73011/200000)⟩, ⟨areaIndex (0,3,4),true,(304399/1000000)⟩, ⟨areaIndex (0,3,8),true,(118399/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 15,[6],⟨areaIndex (3,4,5),false,(517491/1000000)⟩⟩, .support 17 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [22, 283] ⟨areaIndex (1,5,9),true,(182573/1000000)⟩,
   .support 31 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [22, 31] ⟨areaIndex (1,8,9),true,(88419/500000)⟩, .support 32 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [22, 39] ⟨areaIndex (1,3,9),true,(127487/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[8, 332, 342, 32, 336, 20, 317],⟨areaIndex (5,7,8),true,(20733/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[7, 329, 339, 37, 9, 6],⟨areaIndex (1,3,8),false,(287067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,5,9, true⟩,[8, 330, 340, 38, 337, 4, 289],⟨areaIndex (5,8,9),false,(195841/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[9, 331, 341, 39, 21, 329, 312],⟨areaIndex (7,8,9),true,(26299/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[2, 319, 34, 336, 348, 25, 340],⟨areaIndex (0,5,7),true,(9683/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[8, 317, 322, 325, 34, 33, 349],⟨areaIndex (0,1,8),true,(195851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[9, 318, 323, 326, 348, 33, 1],⟨areaIndex (0,7,8),true,(26909/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[10, 319, 324, 327, 20, 33, 342],⟨areaIndex (0,8,9),true,(96603/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(96603/500000)⟩, ⟨areaIndex (0,7,8),true,(26909/200000)⟩, ⟨areaIndex (0,1,8),true,(195851/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(9683/100000)⟩, ⟨areaIndex (7,8,9),true,(26299/250000)⟩, ⟨areaIndex (5,8,9),false,(195841/500000)⟩,
   ⟨areaIndex (1,3,8),false,(287067/500000)⟩, ⟨areaIndex (5,7,8),true,(20733/200000)⟩, ⟨areaIndex (1,3,9),true,(127487/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(88419/500000)⟩, ⟨areaIndex (1,5,9),true,(182573/1000000)⟩, ⟨areaIndex (3,4,5),false,(517491/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,0,1, false⟩,[12, 317, 322, 329, 37, 36, 351],⟨areaIndex (0,1,7),true,(47871/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[13, 318, 323, 330, 34, 20, 11],⟨areaIndex (1,5,7),true,(257663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[14, 319, 324, 331, 34, 338, 11],⟨areaIndex (1,7,8),true,(37259/250000)⟩⟩, .regular ⟨.polynomial 18,[2, 353, 343],⟨areaIndex (0,1,3),true,(94371/250000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 350, 340],⟨areaIndex (0,1,4),true,(381851/1000000)⟩⟩, .regular ⟨.polynomial 20,[351, 6, 323],⟨areaIndex (0,4,7),true,(64109/200000)⟩⟩,
   .regular ⟨.polynomial 21,[352, 6, 322],⟨areaIndex (0,4,9),true,(189603/500000)⟩⟩, .regular ⟨.polynomial 33,[347, 5, 333],⟨areaIndex (1,3,5),true,(443663/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[331, 330, 12],⟨areaIndex (3,8,9),true,(72799/250000)⟩⟩, .regular ⟨.polynomial 34,[329, 327, 16],⟨areaIndex (4,5,7),true,(57933/200000)⟩⟩,
   .regular ⟨.polynomial 38,[354, 28, 353, 335, 15],⟨areaIndex (0,3,5),true,(108187/1000000)⟩⟩, .regular ⟨.polynomial 25,[336, 4, 2, 359, 29, 357, 26],⟨areaIndex (5,8,9),true,(154217/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(154217/1000000)⟩, ⟨areaIndex (0,3,5),true,(108187/1000000)⟩, ⟨areaIndex (4,5,7),true,(57933/200000)⟩,
   ⟨areaIndex (3,8,9),true,(72799/250000)⟩, ⟨areaIndex (1,3,5),true,(443663/1000000)⟩, ⟨areaIndex (0,4,9),true,(189603/500000)⟩,
   ⟨areaIndex (0,4,7),true,(64109/200000)⟩, ⟨areaIndex (0,1,4),true,(381851/1000000)⟩, ⟨areaIndex (0,1,3),true,(94371/250000)⟩,
   ⟨areaIndex (1,7,8),true,(37259/250000)⟩, ⟨areaIndex (1,5,7),true,(257663/1000000)⟩, ⟨areaIndex (0,1,7),true,(47871/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 26,[6, 20, 329, 8, 5, 352, 25],⟨areaIndex (0,7,9),true,(89893/500000)⟩⟩, .regular ⟨.polynomial 35,[3, 21, 330, 5, 30, 353, 26],⟨areaIndex (5,7,9),true,(22179/125000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 331, 24, 343, 22, 4, 308],⟨areaIndex (1,4,7),true,(79157/500000)⟩⟩, .regular ⟨.polynomial 27,[4, 331, 340, 8, 359, 342, 310],⟨areaIndex (0,3,8),true,(59283/500000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 362, 344],⟨areaIndex (0,3,4),true,(152283/500000)⟩⟩, .regular ⟨.polynomial 29,[367, 4, 339],⟨areaIndex (0,3,9),true,(182893/500000)⟩⟩,
   .regular ⟨.polynomial 37,[358, 3, 347],⟨areaIndex (1,3,4),true,(172157/500000)⟩⟩, .regular ⟨.polynomial 11,[345, 341, 5],⟨areaIndex (3,5,9),true,(45429/125000)⟩⟩,
   .regular ⟨.polynomial 30,[340, 336, 8],⟨areaIndex (4,5,9),true,(340217/1000000)⟩⟩, .regular ⟨.polynomial 12,[4],⟨areaIndex (0,1,3),false,(347717/500000)⟩⟩,
   .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,4),false,(327843/500000)⟩⟩, .regular ⟨.polynomial 13,[18],⟨areaIndex (1,3,4),false,(618149/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(618149/1000000)⟩, ⟨areaIndex (0,1,4),false,(327843/500000)⟩, ⟨areaIndex (0,1,3),false,(347717/500000)⟩,
   ⟨areaIndex (4,5,9),true,(340217/1000000)⟩, ⟨areaIndex (3,5,9),true,(45429/125000)⟩, ⟨areaIndex (1,3,4),true,(172157/500000)⟩,
   ⟨areaIndex (0,3,9),true,(182893/500000)⟩, ⟨areaIndex (0,3,4),true,(152283/500000)⟩, ⟨areaIndex (0,3,8),true,(59283/500000)⟩,
   ⟨areaIndex (1,4,7),true,(79157/500000)⟩, ⟨areaIndex (5,7,9),true,(22179/125000)⟩, ⟨areaIndex (0,7,9),true,(89893/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 14,[3],⟨areaIndex (3,4,9),false,(6749/12500)⟩⟩, .regular ⟨.polynomial 15,[5],⟨areaIndex (3,4,5),false,(103341/200000)⟩⟩,
   .support 32 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [17, 32] ⟨areaIndex (1,3,9),true,(127769/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[4, 363, 373, 29, 5, 3],⟨areaIndex (1,3,8),false,(35857/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[0, 351, 25, 368, 380, 17, 372],⟨areaIndex (0,5,7),true,(19389/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[3, 349, 354, 357, 379, 23, 0],⟨areaIndex (0,7,8),true,(26933/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[4, 350, 355, 358, 12, 23, 373],⟨areaIndex (0,8,9),true,(193611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,1, false⟩,[6, 348, 353, 360, 27, 26, 382],⟨areaIndex (0,1,7),true,(38351/200000)⟩⟩,
   .regular ⟨.polynomial 18,[0, 382, 372],⟨areaIndex (0,1,3),true,(75551/200000)⟩⟩, .regular ⟨.polynomial 20,[379, 3, 351],⟨areaIndex (0,4,7),true,(64133/200000)⟩⟩,
   .regular ⟨.polynomial 21,[380, 3, 350],⟨areaIndex (0,4,9),true,(379611/1000000)⟩⟩, .regular ⟨.polynomial 26,[1, 8, 352, 2, 0, 375, 11],⟨areaIndex (0,7,9),true,(7209/40000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(7209/40000)⟩, ⟨areaIndex (0,4,9),true,(379611/1000000)⟩, ⟨areaIndex (0,4,7),true,(64133/200000)⟩,
   ⟨areaIndex (0,1,3),true,(75551/200000)⟩, ⟨areaIndex (0,1,7),true,(38351/200000)⟩, ⟨areaIndex (0,8,9),true,(193611/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(26933/200000)⟩, ⟨areaIndex (0,5,7),true,(19389/200000)⟩, ⟨areaIndex (1,3,8),false,(35857/62500)⟩,
   ⟨areaIndex (1,3,9),true,(127769/1000000)⟩, ⟨areaIndex (3,4,5),false,(103341/200000)⟩, ⟨areaIndex (3,4,9),false,(6749/12500)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 29,[386, 0, 358],⟨areaIndex (0,3,9),true,(14649/40000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(14649/40000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(14649/40000)⟩, ⟨areaIndex (0,7,9),true,(7209/40000)⟩]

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
  have hsub : exported.all (state29.contains) = true := by decide +kernel
  intro e he
  exact hb30 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmpmpmpmStage1
