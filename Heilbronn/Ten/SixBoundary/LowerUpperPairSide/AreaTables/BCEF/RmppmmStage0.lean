module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(838053/1000000)), ((105659/1000000),(28713/50000)), ((206633/500000),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(881867/1000000)), ((415943/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((198659/1000000),(907/1000)), ((119811/1000000),(333687/500000)), ((198659/1000000),(907/1000)), ((179717/500000),(907/1000)), ((148327/250000),(1)), ((119813/1000000),(748499/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (4,7,9) true, Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(584057/1000000)⟩, ⟨areaIndex (2,3,4),false,(865733549/1000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩, ⟨areaIndex (0,2,3),false,(898855084049/1000000000000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(415943/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(415943/1000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(155475030829/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(105659/1000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (584057/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (865733549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (212224997253/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (898855084049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (415943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (415943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (155475030829/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,4,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 7 2 3 4 8

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 7 1 3 4 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,2,3,7)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (1,3,4,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,3,4,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (3,4,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def terms13 : SignedPoly := [((-1),[(1,2,8),(2,4,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,4)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms14 : SignedPoly := [((1),[(3,4,7),(3,4,5)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(3,5,7)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 7) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms15 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms16 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation19 : Relation := .fan (0,1,3) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (2,4,9) 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .fan (2,5,8) 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .fan (3,4,5) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 1 5 0 2 3 4

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 7 0 1 3 4

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 2 7 1 3 4 5

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 3 5 2 4 7 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 3 7 0 1 4 5

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 3 8 0 2 4 5

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 4 8 0 2 3 5

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,3,4,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,2,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (2,4,7,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,5,7,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (3,4,7,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def terms44 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms45 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation46 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def terms47 : SignedPoly := [((0),[]), ((1),[(0,4,5)]), ((-1),[(0,1,5)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((1),[(0,2,3),(0,2,5)]), ((-110889/40000),[(0,2,3)]), ((110889/40000),[(2,3,5)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 3)
        (c := 4) (d := 5) (e := 0) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((833/1000) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (833/1000)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation49 : Relation := .fan (0,3,4) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (2,3,5) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,1,4,5)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (2,3,5,7)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 0 7 2 3 4 5

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (0,3,5,7)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨2,1,4,5,8⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨8,1,2,3,7⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (1,3,7,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (1,3,8) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (1,3,5) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (2,3,4,7)

def clause62 : Clause := [(relation62.index facts true).getD []]

def terms63 : SignedPoly := [((1),[(3,4,5),(3,4,7)]), ((-1023/1000),[(3,4,5)]), ((1023/1000),[(4,5,7)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 5) (c := 0) (d := 7) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   clause44_holds S hs,
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   clause47_holds S hs,
   clause48_holds S hs,
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   clause63_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 13],⟨areaIndex (3,7,8),false,(66471/250000)⟩⟩, .regular ⟨.polynomial 1,[3, 24, 11],⟨areaIndex (1,4,8),false,(522341/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 19, 12],⟨areaIndex (2,3,8),false,(246867/500000)⟩⟩, .regular ⟨.polynomial 3,[34, 13, 26, 24, 5],⟨areaIndex (2,3,8),true,(56543/250000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 16, 37, 25, 7],⟨areaIndex (2,4,5),true,(15891/125000)⟩⟩, .regular ⟨.polynomial 5,[35, 15, 31, 22, 6],⟨areaIndex (1,4,8),true,(46729/200000)⟩⟩,
   .regular ⟨.polynomial 6,[23, 15, 20, 16, 3],⟨areaIndex (4,5,8),true,(21021/200000)⟩⟩, .regular ⟨.polynomial 7,[28, 29, 17, 36, 24, 31, 4],⟨areaIndex (1,4,7),true,(25099/125000)⟩⟩,
   .regular ⟨.polynomial 8,[34, 21, 18, 37, 31, 26, 6],⟨areaIndex (2,3,7),true,(37959/200000)⟩⟩, .regular ⟨.polynomial 9,[44, 43, 0],⟨areaIndex (0,2,3),true,(75159/200000)⟩⟩,
   .regular ⟨.polynomial 10,[12, 4, 20],⟨areaIndex (1,3,8),false,(35481/62500)⟩⟩, .regular ⟨.polynomial 11,[12, 7, 21],⟨areaIndex (2,4,8),false,(273281/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(273281/500000)⟩, ⟨areaIndex (1,3,8),false,(35481/62500)⟩, ⟨areaIndex (0,2,3),true,(75159/200000)⟩,
   ⟨areaIndex (2,3,7),true,(37959/200000)⟩, ⟨areaIndex (1,4,7),true,(25099/125000)⟩, ⟨areaIndex (4,5,8),true,(21021/200000)⟩,
   ⟨areaIndex (1,4,8),true,(46729/200000)⟩, ⟨areaIndex (2,4,5),true,(15891/125000)⟩, ⟨areaIndex (2,3,8),true,(56543/250000)⟩,
   ⟨areaIndex (2,3,8),false,(246867/500000)⟩, ⟨areaIndex (1,4,8),false,(522341/1000000)⟩, ⟨areaIndex (3,7,8),false,(66471/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[22, 21, 5],⟨areaIndex (3,4,5),true,(58221/200000)⟩⟩, .support 13 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [41, 1] ⟨areaIndex (1,2,4),true,(129937/1000000)⟩,
   .support 14 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [25, 14] ⟨areaIndex (3,5,7),true,(119711/1000000)⟩, .support 15 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [43, 4] ⟨areaIndex (1,2,3),true,(124173/1000000)⟩,
   .regular ⟨.polynomial 16,[0],⟨areaIndex (1,2,5),true,(124173/1000000)⟩⟩, .regular ⟨.polynomial 17,[4],⟨areaIndex (2,3,5),false,(141779/200000)⟩⟩,
   .regular ⟨.polynomial 18,[39],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[23, 10, 53, 54, 51, 33, 28],⟨areaIndex (5,7,8),true,(28061/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[22, 31, 12, 44, 47, 39, 36],⟨areaIndex (2,7,9),true,(112341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[23, 31, 15, 44, 5, 42],⟨areaIndex (2,3,8),true,(229413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[24, 32, 16, 45, 8, 23],⟨areaIndex (2,4,8),false,(492121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,5, false⟩,[25, 33, 17, 46, 6, 5, 4],⟨areaIndex (2,5,8),false,(496579/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(496579/1000000)⟩, ⟨areaIndex (2,4,8),false,(492121/1000000)⟩, ⟨areaIndex (2,3,8),true,(229413/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(112341/1000000)⟩, ⟨areaIndex (5,7,8),true,(28061/250000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(141779/200000)⟩, ⟨areaIndex (1,2,5),true,(124173/1000000)⟩, ⟨areaIndex (1,2,3),true,(124173/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(119711/1000000)⟩, ⟨areaIndex (1,2,4),true,(129937/1000000)⟩, ⟨areaIndex (3,4,5),true,(58221/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[25, 34, 41, 2, 8, 26],⟨areaIndex (1,3,8),false,(49671/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[26, 35, 42, 3, 20, 12],⟨areaIndex (4,5,8),true,(10747/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 11, 41, 17, 67, 66, 64],⟨areaIndex (0,1,7),true,(117401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[4, 33, 40, 45, 9, 14, 36],⟨areaIndex (3,5,7),false,(368377/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 62, 52],⟨areaIndex (0,1,3),true,(303401/1000000)⟩⟩, .regular ⟨.polynomial 20,[47, 8, 34],⟨areaIndex (2,4,9),true,(298341/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[45, 43, 10],⟨areaIndex (2,5,8),true,(74561/250000)⟩⟩, .regular ⟨.polynomial 22,[41, 40, 5],⟨areaIndex (3,4,5),true,(29347/100000)⟩⟩,
   .regular ⟨.polynomial 23,[22, 27, 68, 53, 14],⟨areaIndex (0,2,4),true,(79219/500000)⟩⟩, .regular ⟨.polynomial 24,[17, 28, 16, 54, 15],⟨areaIndex (1,2,4),true,(17979/125000)⟩⟩,
   .regular ⟨.polynomial 25,[36, 16, 18, 2, 55],⟨areaIndex (1,3,5),false,(215257/250000)⟩⟩, .regular ⟨.polynomial 26,[74, 3, 68, 61, 38],⟨areaIndex (1,4,5),true,(112557/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(112557/1000000)⟩, ⟨areaIndex (1,3,5),false,(215257/250000)⟩, ⟨areaIndex (1,2,4),true,(17979/125000)⟩,
   ⟨areaIndex (0,2,4),true,(79219/500000)⟩, ⟨areaIndex (3,4,5),true,(29347/100000)⟩, ⟨areaIndex (2,5,8),true,(74561/250000)⟩,
   ⟨areaIndex (2,4,9),true,(298341/1000000)⟩, ⟨areaIndex (0,1,3),true,(303401/1000000)⟩, ⟨areaIndex (3,5,7),false,(368377/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(117401/1000000)⟩, ⟨areaIndex (4,5,8),true,(10747/100000)⟩, ⟨areaIndex (1,3,8),false,(49671/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 4,[3, 4, 69, 57, 17],⟨areaIndex (0,3,4),true,(362871/1000000)⟩⟩, .regular ⟨.polynomial 27,[3, 5, 1, 58, 39],⟨areaIndex (2,4,5),true,(6727/50000)⟩⟩,
   .regular ⟨.polynomial 5,[4, 48, 64, 55, 39],⟨areaIndex (1,4,8),true,(119553/500000)⟩⟩, .regular ⟨.polynomial 28,[1, 49, 56, 7, 40],⟨areaIndex (4,5,8),true,(109029/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[76, 8, 73, 60, 21],⟨areaIndex (0,3,5),true,(43121/200000)⟩⟩, .regular ⟨.polynomial 30,[77, 1, 74, 10, 22],⟨areaIndex (0,5,8),true,(123779/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[66, 55, 64, 33, 41],⟨areaIndex (1,2,7),true,(19783/200000)⟩⟩, .regular ⟨.polynomial 32,[33, 7, 64, 81, 6, 26, 8],⟨areaIndex (0,2,4),true,(5513/31250)⟩⟩,
   .regular ⟨.polynomial 7,[65, 66, 54, 1, 61, 68, 41],⟨areaIndex (1,4,7),true,(100953/500000)⟩⟩, .regular ⟨.polynomial 33,[16, 63, 8, 2, 84, 36, 47],⟨areaIndex (0,2,7),true,(47053/500000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 3, 10, 37, 71, 64, 48],⟨areaIndex (2,5,7),true,(99597/1000000)⟩⟩, .regular ⟨.polynomial 8,[73, 60, 57, 4, 70, 65, 45],⟨areaIndex (2,3,7),true,(2982/15625)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(2982/15625)⟩, ⟨areaIndex (2,5,7),true,(99597/1000000)⟩, ⟨areaIndex (0,2,7),true,(47053/500000)⟩,
   ⟨areaIndex (1,4,7),true,(100953/500000)⟩, ⟨areaIndex (0,2,4),true,(5513/31250)⟩, ⟨areaIndex (1,2,7),true,(19783/200000)⟩,
   ⟨areaIndex (0,5,8),true,(123779/1000000)⟩, ⟨areaIndex (0,3,5),true,(43121/200000)⟩, ⟨areaIndex (4,5,8),true,(109029/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(119553/500000)⟩, ⟨areaIndex (2,4,5),true,(6727/50000)⟩, ⟨areaIndex (0,3,4),true,(362871/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 35,[66, 57, 61, 16, 65, 33, 30],⟨areaIndex (4,7,8),true,(19563/200000)⟩⟩, .regular ⟨.polynomial 36,[13, 83, 82, 73, 87, 60, 21],⟨areaIndex (0,1,4),true,(12233/100000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 59, 83, 28, 86, 60, 31],⟨areaIndex (0,3,8),true,(37901/250000)⟩⟩, .regular ⟨.polynomial 38,[41, 11, 10, 68, 87, 61, 33],⟨areaIndex (0,4,8),true,(77427/500000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 86, 4],⟨areaIndex (0,2,3),true,(188977/500000)⟩⟩, .regular ⟨.polynomial 39,[2, 1, 63],⟨areaIndex (0,3,4),true,(199729/500000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 76, 67],⟨areaIndex (1,2,8),true,(56983/200000)⟩⟩, .regular ⟨.polynomial 41,[73, 68, 6],⟨areaIndex (2,4,8),true,(56763/200000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 69, 36],⟨areaIndex (2,5,8),true,(304841/1000000)⟩⟩, .regular ⟨.polynomial 12,[67, 66, 17],⟨areaIndex (3,4,5),true,(295029/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[68, 66, 9],⟨areaIndex (3,4,7),true,(56763/200000)⟩⟩, .support 13 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [4, 36] ⟨areaIndex (1,2,4),true,(73927/500000)⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(73927/500000)⟩, ⟨areaIndex (3,4,7),true,(56763/200000)⟩, ⟨areaIndex (3,4,5),true,(295029/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(304841/1000000)⟩, ⟨areaIndex (2,4,8),true,(56763/200000)⟩, ⟨areaIndex (1,2,8),true,(56983/200000)⟩,
   ⟨areaIndex (0,3,4),true,(199729/500000)⟩, ⟨areaIndex (0,2,3),true,(188977/500000)⟩, ⟨areaIndex (0,4,8),true,(77427/500000)⟩,
   ⟨areaIndex (0,3,8),true,(37901/250000)⟩, ⟨areaIndex (0,1,4),true,(12233/100000)⟩, ⟨areaIndex (4,7,8),true,(19563/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.support 44 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [5, 36] ⟨areaIndex (1,2,5),true,(146613/1000000)⟩, .support 14 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [2, 61] ⟨areaIndex (3,5,7),true,(121777/1000000)⟩,
   .support 15 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [7, 37] ⟨areaIndex (1,2,3),true,(9161/62500)⟩, .regular ⟨.polynomial 17,[5],⟨areaIndex (2,3,5),false,(704971/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[26],⟨areaIndex (2,3,4),false,(43273/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[69, 17, 99, 19, 23, 8, 74],⟨areaIndex (5,7,8),true,(121453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[68, 7, 21, 90, 93, 85, 36],⟨areaIndex (2,7,9),true,(7147/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[69, 77, 28, 90, 4, 88],⟨areaIndex (2,3,8),true,(231743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[70, 78, 29, 91, 8, 3],⟨areaIndex (2,4,8),false,(490099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[4, 79, 13, 1, 105, 28, 102],⟨areaIndex (0,5,8),true,(66603/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[5, 80, 14, 2, 7, 72],⟨areaIndex (1,3,8),false,(489201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[6, 81, 15, 3, 6],⟨areaIndex (2,3,8),false,(97729/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(97729/200000)⟩, ⟨areaIndex (1,3,8),false,(489201/1000000)⟩, ⟨areaIndex (0,5,8),true,(66603/500000)⟩,
   ⟨areaIndex (2,4,8),false,(490099/1000000)⟩, ⟨areaIndex (2,3,8),true,(231743/1000000)⟩, ⟨areaIndex (2,7,9),true,(7147/62500)⟩,
   ⟨areaIndex (5,7,8),true,(121453/1000000)⟩, ⟨areaIndex (2,3,4),false,(43273/50000)⟩, ⟨areaIndex (2,3,5),false,(704971/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(9161/62500)⟩, ⟨areaIndex (3,5,7),true,(121777/1000000)⟩, ⟨areaIndex (1,2,5),true,(146613/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[7, 82, 16, 4, 34, 14],⟨areaIndex (4,5,8),true,(111207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[9, 11, 26, 25, 114, 44, 111],⟨areaIndex (0,1,7),true,(4909/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[5, 25, 87, 92, 10, 16, 83],⟨areaIndex (3,5,7),false,(363793/1000000)⟩⟩, .regular ⟨.polynomial 45,[97, 26],⟨areaIndex (1,3,4),true,(139533/200000)⟩⟩,
   .regular ⟨.polynomial 0,[11, 89],⟨areaIndex (3,7,8),false,(26561/100000)⟩⟩, .regular ⟨.polynomial 19,[3, 111, 101],⟨areaIndex (0,1,3),true,(12349/40000)⟩⟩,
   .regular ⟨.polynomial 20,[96, 11, 83],⟨areaIndex (2,4,9),true,(4693/15625)⟩⟩, .regular ⟨.polynomial 21,[32, 92, 13],⟨areaIndex (2,5,8),true,(6281/20000)⟩⟩,
   .regular ⟨.polynomial 22,[90, 89, 7],⟨areaIndex (3,4,5),true,(297207/1000000)⟩⟩, .regular ⟨.polynomial 24,[18, 43, 20, 102, 17],⟨areaIndex (1,2,4),true,(10769/62500)⟩⟩,
   .regular ⟨.polynomial 46,[85, 18, 29, 1, 103],⟨areaIndex (0,3,5),false,(700461/1000000)⟩⟩, .regular ⟨.polynomial 25,[85, 19, 20, 2, 104],⟨areaIndex (1,3,5),false,(211427/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,5),false,(211427/250000)⟩, ⟨areaIndex (0,3,5),false,(700461/1000000)⟩, ⟨areaIndex (1,2,4),true,(10769/62500)⟩,
   ⟨areaIndex (3,4,5),true,(297207/1000000)⟩, ⟨areaIndex (2,5,8),true,(6281/20000)⟩, ⟨areaIndex (2,4,9),true,(4693/15625)⟩,
   ⟨areaIndex (0,1,3),true,(12349/40000)⟩, ⟨areaIndex (3,7,8),false,(26561/100000)⟩, ⟨areaIndex (1,3,4),true,(139533/200000)⟩,
   ⟨areaIndex (3,5,7),false,(363793/1000000)⟩, ⟨areaIndex (0,1,7),true,(4909/40000)⟩, ⟨areaIndex (4,5,8),true,(111207/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 26,[34, 3, 117, 8, 87],⟨areaIndex (1,4,5),true,(5963/50000)⟩⟩, .regular ⟨.polynomial 4,[88, 66, 41, 4, 106],⟨areaIndex (0,4,5),false,(298749/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4, 5, 1, 107, 88],⟨areaIndex (2,4,5),true,(37451/250000)⟩⟩, .regular ⟨.polynomial 27,[89, 68, 2, 108, 6],⟨areaIndex (1,2,4),false,(8029/12500)⟩⟩,
   .regular ⟨.polynomial 5,[6, 98, 12, 32, 23],⟨areaIndex (1,4,8),true,(30913/125000)⟩⟩, .regular ⟨.polynomial 29,[125, 8, 122, 109, 70],⟨areaIndex (0,3,5),true,(216741/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 71, 123, 110, 9],⟨areaIndex (0,2,5),false,(591031/1000000)⟩⟩, .regular ⟨.polynomial 31,[115, 104, 113, 43, 14],⟨areaIndex (1,2,7),true,(19877/200000)⟩⟩,
   .regular ⟨.polynomial 6,[36, 101, 12, 102, 20],⟨areaIndex (4,5,8),true,(56893/500000)⟩⟩, .regular ⟨.polynomial 32,[40, 8, 114, 131, 39, 32, 9],⟨areaIndex (0,2,4),true,(39773/200000)⟩⟩,
   .regular ⟨.polynomial 7,[115, 116, 104, 2, 38, 118, 22],⟨areaIndex (1,4,7),true,(41003/200000)⟩⟩, .regular ⟨.polynomial 33,[17, 113, 41, 3, 45, 47, 97],⟨areaIndex (0,2,7),true,(51299/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(51299/500000)⟩, ⟨areaIndex (1,4,7),true,(41003/200000)⟩, ⟨areaIndex (0,2,4),true,(39773/200000)⟩,
   ⟨areaIndex (4,5,8),true,(56893/500000)⟩, ⟨areaIndex (1,2,7),true,(19877/200000)⟩, ⟨areaIndex (0,2,5),false,(591031/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(216741/1000000)⟩, ⟨areaIndex (1,4,8),true,(30913/125000)⟩, ⟨areaIndex (1,2,4),false,(8029/12500)⟩,
   ⟨areaIndex (2,4,5),true,(37451/250000)⟩, ⟨areaIndex (0,4,5),false,(298749/1000000)⟩, ⟨areaIndex (1,4,5),true,(5963/50000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 34,[15, 4, 11, 48, 121, 114, 98],⟨areaIndex (2,5,7),true,(101729/1000000)⟩⟩, .regular ⟨.polynomial 8,[21, 110, 107, 5, 120, 115, 95],⟨areaIndex (2,3,7),true,(5987/31250)⟩⟩,
   .regular ⟨.polynomial 35,[116, 107, 111, 17, 42, 36, 34],⟨areaIndex (4,7,8),true,(50251/500000)⟩⟩, .regular ⟨.polynomial 36,[14, 133, 132, 123, 137, 40, 24],⟨areaIndex (0,1,4),true,(3963/31250)⟩⟩,
   .regular ⟨.polynomial 37,[6, 109, 133, 32, 136, 110, 81],⟨areaIndex (0,3,8),true,(31827/200000)⟩⟩, .regular ⟨.polynomial 38,[48, 8, 11, 45, 137, 111, 37],⟨areaIndex (0,4,8),true,(16053/100000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 136, 4],⟨areaIndex (0,2,3),true,(193591/500000)⟩⟩, .regular ⟨.polynomial 39,[2, 1, 113],⟨areaIndex (0,3,4),true,(82533/200000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 126, 117],⟨areaIndex (1,2,8),true,(57077/200000)⟩⟩, .regular ⟨.polynomial 41,[123, 118, 6],⟨areaIndex (2,4,8),true,(143251/500000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 119, 40],⟨areaIndex (2,5,8),true,(158091/500000)⟩⟩, .regular ⟨.polynomial 12,[117, 116, 14],⟨areaIndex (3,4,5),true,(149893/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(149893/500000)⟩, ⟨areaIndex (2,5,8),true,(158091/500000)⟩, ⟨areaIndex (2,4,8),true,(143251/500000)⟩,
   ⟨areaIndex (1,2,8),true,(57077/200000)⟩, ⟨areaIndex (0,3,4),true,(82533/200000)⟩, ⟨areaIndex (0,2,3),true,(193591/500000)⟩,
   ⟨areaIndex (0,4,8),true,(16053/100000)⟩, ⟨areaIndex (0,3,8),true,(31827/200000)⟩, ⟨areaIndex (0,1,4),true,(3963/31250)⟩,
   ⟨areaIndex (4,7,8),true,(50251/500000)⟩, ⟨areaIndex (2,3,7),true,(5987/31250)⟩, ⟨areaIndex (2,5,7),true,(101729/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 43,[118, 116, 9],⟨areaIndex (3,4,7),true,(143251/500000)⟩⟩, .support 14 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 109] ⟨areaIndex (3,5,7),true,(12293/100000)⟩,
   .support 15 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [5, 39] ⟨areaIndex (1,2,3),true,(148913/1000000)⟩, .regular ⟨.polynomial 16,[0],⟨areaIndex (1,2,5),true,(148913/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[26],⟨areaIndex (0,1,5),false,(298749/1000000)⟩⟩, .regular ⟨.polynomial 17,[5],⟨areaIndex (2,3,5),false,(350107/500000)⟩⟩,
   .regular ⟨.polynomial 18,[27],⟨areaIndex (2,3,4),false,(212549/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[119, 17, 149, 19, 45, 8, 124],⟨areaIndex (5,7,8),true,(124661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[118, 7, 21, 140, 143, 135, 37],⟨areaIndex (2,7,9),true,(114561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[119, 127, 28, 140, 6, 138],⟨areaIndex (2,3,8),true,(115993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[120, 128, 29, 141, 36, 3],⟨areaIndex (2,4,8),false,(478641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[4, 129, 13, 1, 25, 15],⟨areaIndex (0,4,8),true,(80407/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(80407/500000)⟩, ⟨areaIndex (2,4,8),false,(478641/1000000)⟩, ⟨areaIndex (2,3,8),true,(115993/500000)⟩,
   ⟨areaIndex (2,7,9),true,(114561/1000000)⟩, ⟨areaIndex (5,7,8),true,(124661/1000000)⟩, ⟨areaIndex (2,3,4),false,(212549/250000)⟩,
   ⟨areaIndex (2,3,5),false,(350107/500000)⟩, ⟨areaIndex (0,1,5),false,(298749/1000000)⟩, ⟨areaIndex (1,2,5),true,(148913/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(148913/1000000)⟩, ⟨areaIndex (3,5,7),true,(12293/100000)⟩, ⟨areaIndex (3,4,7),true,(143251/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[5, 130, 14, 2, 156, 30, 153],⟨areaIndex (0,5,8),true,(67349/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[6, 131, 15, 3, 10, 123],⟨areaIndex (1,3,8),false,(95769/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[7, 132, 16, 4, 7],⟨areaIndex (2,3,8),false,(235347/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[8, 133, 17, 5, 36, 15],⟨areaIndex (4,5,8),true,(117409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 14, 27, 26, 165, 46, 162],⟨areaIndex (0,1,7),true,(124341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[6, 26, 138, 143, 11, 17, 134],⟨areaIndex (3,5,7),false,(351793/1000000)⟩⟩,
   .support 48 ⟨areaIndex (0,2,3), areaIndex (0,2,5), areaIndex (2,3,5), (110889/40000)⟩ [12, 35] ⟨areaIndex (0,2,3),false,(889949/1000000)⟩, .regular ⟨.polynomial 45,[149, 28],⟨areaIndex (1,3,4),true,(10943/15625)⟩⟩,
   .regular ⟨.polynomial 0,[13, 141],⟨areaIndex (3,7,8),false,(125173/500000)⟩⟩, .regular ⟨.polynomial 19,[4, 163, 153],⟨areaIndex (0,1,3),true,(310341/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[29, 10, 140],⟨areaIndex (0,3,4),true,(412949/1000000)⟩⟩, .regular ⟨.polynomial 50,[33, 34, 21],⟨areaIndex (2,3,5),true,(416243/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(416243/1000000)⟩, ⟨areaIndex (0,3,4),true,(412949/1000000)⟩, ⟨areaIndex (0,1,3),true,(310341/1000000)⟩,
   ⟨areaIndex (3,7,8),false,(125173/500000)⟩, ⟨areaIndex (1,3,4),true,(10943/15625)⟩, ⟨areaIndex (0,2,3),false,(889949/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(351793/1000000)⟩, ⟨areaIndex (0,1,7),true,(124341/1000000)⟩, ⟨areaIndex (4,5,8),true,(117409/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(235347/500000)⟩, ⟨areaIndex (1,3,8),false,(95769/200000)⟩, ⟨areaIndex (0,5,8),true,(67349/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 20,[150, 15, 137],⟨areaIndex (2,4,9),true,(300561/1000000)⟩⟩, .regular ⟨.polynomial 21,[36, 146, 17],⟨areaIndex (2,5,8),true,(31939/100000)⟩⟩,
   .regular ⟨.polynomial 22,[144, 143, 10],⟨areaIndex (3,4,5),true,(303409/1000000)⟩⟩, .regular ⟨.polynomial 24,[24, 48, 23, 156, 21],⟨areaIndex (1,2,4),true,(179449/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[48, 22, 25, 49, 157],⟨areaIndex (1,2,5),false,(76991/125000)⟩⟩, .regular ⟨.polynomial 46,[140, 23, 34, 2, 158],⟨areaIndex (0,3,5),false,(68723/100000)⟩⟩,
   .regular ⟨.polynomial 25,[140, 24, 27, 3, 159],⟨areaIndex (1,3,5),false,(418623/500000)⟩⟩, .regular ⟨.polynomial 26,[39, 4, 172, 11, 142],⟨areaIndex (1,4,5),true,(122051/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[143, 121, 173, 161, 5],⟨areaIndex (0,2,4),false,(643427/1000000)⟩⟩, .regular ⟨.polynomial 4,[144, 122, 47, 6, 162],⟨areaIndex (0,4,5),false,(143679/500000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 7, 2, 163, 144],⟨areaIndex (2,4,5),true,(155589/1000000)⟩⟩, .regular ⟨.polynomial 27,[145, 124, 3, 164, 8],⟨areaIndex (1,2,4),false,(622807/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(622807/1000000)⟩, ⟨areaIndex (2,4,5),true,(155589/1000000)⟩, ⟨areaIndex (0,4,5),false,(143679/500000)⟩,
   ⟨areaIndex (0,2,4),false,(643427/1000000)⟩, ⟨areaIndex (1,4,5),true,(122051/1000000)⟩, ⟨areaIndex (1,3,5),false,(418623/500000)⟩,
   ⟨areaIndex (0,3,5),false,(68723/100000)⟩, ⟨areaIndex (1,2,5),false,(76991/125000)⟩, ⟨areaIndex (1,2,4),true,(179449/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(303409/1000000)⟩, ⟨areaIndex (2,5,8),true,(31939/100000)⟩, ⟨areaIndex (2,4,9),true,(300561/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 27,[146, 125, 8, 9, 165],⟨areaIndex (1,4,5),false,(157941/500000)⟩⟩, .regular ⟨.polynomial 5,[9, 155, 17, 39, 30],⟨areaIndex (1,4,8),true,(63909/250000)⟩⟩,
   .regular ⟨.polynomial 29,[182, 11, 179, 14, 127],⟨areaIndex (0,3,5),true,(218717/1000000)⟩⟩, .regular ⟨.polynomial 29,[9, 128, 180, 15, 12],⟨areaIndex (0,2,5),false,(282757/500000)⟩⟩,
   .regular ⟨.polynomial 31,[172, 161, 170, 50, 19],⟨areaIndex (1,2,7),true,(52859/500000)⟩⟩, .regular ⟨.polynomial 6,[43, 158, 15, 159, 26],⟨areaIndex (4,5,8),true,(3741/31250)⟩⟩,
   .regular ⟨.polynomial 32,[47, 10, 171, 188, 19, 38, 11],⟨areaIndex (0,2,4),true,(206977/1000000)⟩⟩, .regular ⟨.polynomial 7,[172, 173, 161, 2, 45, 175, 28],⟨areaIndex (1,4,7),true,(42923/200000)⟩⟩,
   .regular ⟨.polynomial 33,[22, 170, 21, 3, 52, 54, 154],⟨areaIndex (0,2,7),true,(108251/1000000)⟩⟩, .regular ⟨.polynomial 34,[18, 4, 13, 55, 178, 171, 155],⟨areaIndex (2,5,7),true,(105263/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[26, 167, 164, 5, 177, 172, 152],⟨areaIndex (2,3,7),true,(19319/100000)⟩⟩, .regular ⟨.polynomial 35,[173, 164, 168, 20, 49, 45, 41],⟨areaIndex (4,7,8),true,(25737/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(25737/250000)⟩, ⟨areaIndex (2,3,7),true,(19319/100000)⟩, ⟨areaIndex (2,5,7),true,(105263/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(108251/1000000)⟩, ⟨areaIndex (1,4,7),true,(42923/200000)⟩, ⟨areaIndex (0,2,4),true,(206977/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(3741/31250)⟩, ⟨areaIndex (1,2,7),true,(52859/500000)⟩, ⟨areaIndex (0,2,5),false,(282757/500000)⟩,
   ⟨areaIndex (0,3,5),true,(218717/1000000)⟩, ⟨areaIndex (1,4,8),true,(63909/250000)⟩, ⟨areaIndex (1,4,5),false,(157941/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 36,[16, 190, 189, 180, 194, 47, 30],⟨areaIndex (0,1,4),true,(13259/100000)⟩⟩, .regular ⟨.polynomial 37,[6, 166, 190, 39, 193, 167, 138],⟨areaIndex (0,3,8),true,(6467/40000)⟩⟩,
   .regular ⟨.polynomial 38,[55, 8, 11, 52, 194, 168, 44],⟨areaIndex (0,4,8),true,(168037/1000000)⟩⟩, .regular ⟨.polynomial 51,[46, 192, 14],⟨areaIndex (0,1,4),false,(521631/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[7, 194, 5],⟨areaIndex (0,2,3),true,(394441/1000000)⟩⟩, .regular ⟨.polynomial 39,[3, 2, 171],⟨areaIndex (0,3,4),true,(52839/125000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 184, 175],⟨areaIndex (1,2,8),true,(145859/500000)⟩⟩, .regular ⟨.polynomial 52,[8, 9, 53],⟨areaIndex (2,3,5),true,(421383/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[182, 177, 8],⟨areaIndex (2,4,8),true,(72237/250000)⟩⟩, .regular ⟨.polynomial 42,[11, 178, 49],⟨areaIndex (2,5,8),true,(80731/250000)⟩⟩,
   .regular ⟨.polynomial 12,[176, 175, 16],⟨areaIndex (3,4,5),true,(19107/62500)⟩⟩, .regular ⟨.polynomial 43,[177, 175, 11],⟨areaIndex (3,4,7),true,(72237/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(72237/250000)⟩, ⟨areaIndex (3,4,5),true,(19107/62500)⟩, ⟨areaIndex (2,5,8),true,(80731/250000)⟩,
   ⟨areaIndex (2,4,8),true,(72237/250000)⟩, ⟨areaIndex (2,3,5),true,(421383/1000000)⟩, ⟨areaIndex (1,2,8),true,(145859/500000)⟩,
   ⟨areaIndex (0,3,4),true,(52839/125000)⟩, ⟨areaIndex (0,2,3),true,(394441/1000000)⟩, ⟨areaIndex (0,1,4),false,(521631/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(168037/1000000)⟩, ⟨areaIndex (0,3,8),true,(6467/40000)⟩, ⟨areaIndex (0,1,4),true,(13259/100000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.support 14 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 168] ⟨areaIndex (3,5,7),true,(6199/50000)⟩, .support 15 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [6, 47] ⟨areaIndex (1,2,3),true,(15517/100000)⟩,
   .regular ⟨.polynomial 16,[0],⟨areaIndex (1,2,5),true,(15517/100000)⟩⟩, .regular ⟨.polynomial 16,[34],⟨areaIndex (1,2,3),false,(76991/125000)⟩⟩,
   .regular ⟨.polynomial 47,[30],⟨areaIndex (0,1,5),false,(143679/500000)⟩⟩, .regular ⟨.polynomial 17,[6],⟨areaIndex (2,3,5),false,(43393/62500)⟩⟩,
   .regular ⟨.polynomial 17,[10],⟨areaIndex (3,4,5),false,(578617/1000000)⟩⟩, .regular ⟨.polynomial 18,[32],⟨areaIndex (2,3,4),false,(844411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[49, 21, 210, 23, 55, 10, 185],⟨areaIndex (5,7,8),true,(63039/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[179, 9, 25, 201, 204, 196, 44],⟨areaIndex (2,7,9),true,(114583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, false⟩,[180, 188, 32, 201, 18, 181],⟨areaIndex (0,4,8),false,(110009/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[181, 189, 33, 202, 9, 200],⟨areaIndex (2,3,8),true,(232637/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(232637/1000000)⟩, ⟨areaIndex (0,4,8),false,(110009/200000)⟩, ⟨areaIndex (2,7,9),true,(114583/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(63039/500000)⟩, ⟨areaIndex (2,3,4),false,(844411/1000000)⟩, ⟨areaIndex (3,4,5),false,(578617/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(43393/62500)⟩, ⟨areaIndex (0,1,5),false,(143679/500000)⟩, ⟨areaIndex (1,2,3),false,(76991/125000)⟩,
   ⟨areaIndex (1,2,5),true,(15517/100000)⟩, ⟨areaIndex (1,2,3),true,(15517/100000)⟩, ⟨areaIndex (3,5,7),true,(6199/50000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[182, 190, 34, 203, 44, 4],⟨areaIndex (2,4,8),false,(474519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,5, false⟩,[183, 191, 35, 204, 10, 7, 162],⟨areaIndex (2,5,8),false,(19393/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 14, 200, 27, 223, 52, 25],⟨areaIndex (0,1,7),true,(62997/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[7, 193, 18, 3, 11, 39],⟨areaIndex (1,2,8),false,(27593/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[8, 194, 19, 4, 14, 186],⟨areaIndex (1,3,8),false,(472719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[9, 195, 20, 5, 9],⟨areaIndex (2,3,8),false,(462463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[10, 196, 21, 6, 43, 19],⟨areaIndex (4,5,8),true,(121747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[6, 31, 200, 205, 13, 20, 196],⟨areaIndex (3,5,7),false,(172001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[6, 11, 201, 34, 47, 221, 9],⟨areaIndex (0,4,7),false,(48189/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[7, 12, 202, 35, 210, 22, 199],⟨areaIndex (3,4,7),true,(290091/1000000)⟩⟩,
   .support 48 ⟨areaIndex (0,2,3), areaIndex (0,2,5), areaIndex (2,3,5), (110889/40000)⟩ [16, 42] ⟨areaIndex (0,2,3),false,(436107/500000)⟩, .regular ⟨.polynomial 45,[213, 35],⟨areaIndex (1,3,4),true,(351399/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(351399/500000)⟩, ⟨areaIndex (0,2,3),false,(436107/500000)⟩, ⟨areaIndex (3,4,7),true,(290091/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(48189/100000)⟩, ⟨areaIndex (3,5,7),false,(172001/500000)⟩, ⟨areaIndex (4,5,8),true,(121747/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(462463/1000000)⟩, ⟨areaIndex (1,3,8),false,(472719/1000000)⟩, ⟨areaIndex (1,2,8),false,(27593/50000)⟩,
   ⟨areaIndex (0,1,7),true,(62997/500000)⟩, ⟨areaIndex (2,5,8),false,(19393/40000)⟩, ⟨areaIndex (2,4,8),false,(474519/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 0,[16, 205],⟨areaIndex (3,7,8),false,(244561/1000000)⟩⟩, .regular ⟨.polynomial 19,[10, 227, 217],⟨areaIndex (0,1,3),true,(155997/500000)⟩⟩,
   .regular ⟨.polynomial 50,[39, 40, 25],⟨areaIndex (2,3,5),true,(422433/1000000)⟩⟩, .regular ⟨.polynomial 20,[213, 17, 200],⟨areaIndex (2,4,9),true,(300583/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[42, 209, 19],⟨areaIndex (2,5,8),true,(324341/1000000)⟩⟩, .regular ⟨.polynomial 22,[207, 206, 10],⟨areaIndex (3,4,5),true,(307747/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[28, 55, 27, 219, 24],⟨areaIndex (1,2,4),true,(189879/1000000)⟩⟩, .regular ⟨.polynomial 24,[55, 25, 29, 56, 220],⟨areaIndex (1,2,5),false,(294139/500000)⟩⟩,
   .regular ⟨.polynomial 46,[203, 26, 39, 2, 221],⟨areaIndex (0,3,5),false,(337171/500000)⟩⟩, .regular ⟨.polynomial 25,[203, 27, 31, 3, 222],⟨areaIndex (1,3,5),false,(51619/62500)⟩⟩,
   .regular ⟨.polynomial 26,[45, 4, 235, 10, 205],⟨areaIndex (1,4,5),true,(125061/1000000)⟩⟩, .regular ⟨.polynomial 4,[206, 184, 236, 224, 5],⟨areaIndex (0,2,4),false,(634357/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,4),false,(634357/1000000)⟩, ⟨areaIndex (1,4,5),true,(125061/1000000)⟩, ⟨areaIndex (1,3,5),false,(51619/62500)⟩,
   ⟨areaIndex (0,3,5),false,(337171/500000)⟩, ⟨areaIndex (1,2,5),false,(294139/500000)⟩, ⟨areaIndex (1,2,4),true,(189879/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(307747/1000000)⟩, ⟨areaIndex (2,5,8),true,(324341/1000000)⟩, ⟨areaIndex (2,4,9),true,(300583/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(422433/1000000)⟩, ⟨areaIndex (0,1,3),true,(155997/500000)⟩, ⟨areaIndex (3,7,8),false,(244561/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 4,[207, 185, 53, 6, 225],⟨areaIndex (0,4,5),false,(141259/500000)⟩⟩, .regular ⟨.polynomial 27,[6, 7, 2, 226, 207],⟨areaIndex (2,4,5),true,(10149/62500)⟩⟩,
   .regular ⟨.polynomial 27,[208, 187, 3, 227, 8],⟨areaIndex (1,2,4),false,(15181/25000)⟩⟩, .regular ⟨.polynomial 27,[209, 188, 8, 9, 228],⟨areaIndex (1,4,5),false,(62027/200000)⟩⟩,
   .regular ⟨.polynomial 5,[9, 218, 16, 43, 32],⟨areaIndex (1,4,8),true,(130701/500000)⟩⟩, .regular ⟨.polynomial 28,[3, 219, 44, 11, 33],⟨areaIndex (4,5,8),true,(123191/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[248, 4, 243, 39, 2],⟨areaIndex (0,2,5),true,(11903/125000)⟩⟩, .regular ⟨.polynomial 29,[0, 13, 244, 16, 192],⟨areaIndex (0,3,5),true,(112077/500000)⟩⟩,
   .regular ⟨.polynomial 29,[11, 193, 245, 17, 14],⟨areaIndex (0,2,5),false,(542857/1000000)⟩⟩, .regular ⟨.polynomial 30,[2, 3, 246, 16, 194],⟨areaIndex (0,5,8),true,(136909/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[238, 227, 236, 59, 21],⟨areaIndex (1,2,7),true,(10883/100000)⟩⟩, .regular ⟨.polynomial 6,[50, 224, 18, 225, 29],⟨areaIndex (4,5,8),true,(12333/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(12333/100000)⟩, ⟨areaIndex (1,2,7),true,(10883/100000)⟩, ⟨areaIndex (0,5,8),true,(136909/1000000)⟩,
   ⟨areaIndex (0,2,5),false,(542857/1000000)⟩, ⟨areaIndex (0,3,5),true,(112077/500000)⟩, ⟨areaIndex (0,2,5),true,(11903/125000)⟩,
   ⟨areaIndex (4,5,8),true,(123191/1000000)⟩, ⟨areaIndex (1,4,8),true,(130701/500000)⟩, ⟨areaIndex (1,4,5),false,(62027/200000)⟩,
   ⟨areaIndex (1,2,4),false,(15181/25000)⟩, ⟨areaIndex (2,4,5),true,(10149/62500)⟩, ⟨areaIndex (0,4,5),false,(141259/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 54,[42, 27, 18, 63, 10, 250, 237],⟨areaIndex (0,5,7),false,(412327/1000000)⟩⟩, .regular ⟨.polynomial 32,[56, 14, 238, 255, 55, 46, 15],⟨areaIndex (0,2,4),true,(217293/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[239, 240, 228, 3, 53, 242, 32],⟨areaIndex (1,4,7),true,(219553/1000000)⟩⟩, .regular ⟨.polynomial 33,[25, 237, 57, 4, 62, 64, 221],⟨areaIndex (0,2,7),true,(112523/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[22, 5, 17, 65, 245, 238, 222],⟨areaIndex (2,5,7),true,(26929/250000)⟩⟩, .regular ⟨.polynomial 8,[29, 234, 231, 6, 244, 239, 219],⟨areaIndex (2,3,7),true,(9709/50000)⟩⟩,
   .regular ⟨.polynomial 35,[240, 231, 235, 24, 57, 53, 48],⟨areaIndex (4,7,8),true,(105277/1000000)⟩⟩, .regular ⟨.polynomial 36,[20, 257, 256, 247, 261, 33, 35],⟨areaIndex (0,1,4),true,(137377/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 233, 257, 44, 13, 234, 205],⟨areaIndex (0,3,8),true,(41421/250000)⟩⟩, .regular ⟨.polynomial 38,[64, 9, 13, 60, 14, 235, 51],⟨areaIndex (0,4,8),true,(17611/100000)⟩⟩,
   .regular ⟨.polynomial 51,[53, 259, 18],⟨areaIndex (0,1,4),false,(504493/1000000)⟩⟩, .regular ⟨.polynomial 9,[7, 261, 5],⟨areaIndex (0,2,3),true,(399703/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(399703/1000000)⟩, ⟨areaIndex (0,1,4),false,(504493/1000000)⟩, ⟨areaIndex (0,4,8),true,(17611/100000)⟩,
   ⟨areaIndex (0,3,8),true,(41421/250000)⟩, ⟨areaIndex (0,1,4),true,(137377/1000000)⟩, ⟨areaIndex (4,7,8),true,(105277/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(9709/50000)⟩, ⟨areaIndex (2,5,7),true,(26929/250000)⟩, ⟨areaIndex (0,2,7),true,(112523/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(219553/1000000)⟩, ⟨areaIndex (0,2,4),true,(217293/1000000)⟩, ⟨areaIndex (0,5,7),false,(412327/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 39,[3, 2, 238],⟨areaIndex (0,3,4),true,(217397/500000)⟩⟩, .regular ⟨.polynomial 55,[263, 12, 41],⟨areaIndex (0,3,5),false,(663329/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[15, 252, 243],⟨areaIndex (1,2,8),true,(29483/100000)⟩⟩, .regular ⟨.polynomial 52,[9, 10, 62],⟨areaIndex (2,3,5),true,(106469/250000)⟩⟩,
   .regular ⟨.polynomial 41,[250, 245, 9],⟨areaIndex (2,4,8),true,(291277/1000000)⟩⟩, .regular ⟨.polynomial 42,[12, 246, 56],⟨areaIndex (2,5,8),true,(163397/500000)⟩⟩,
   .regular ⟨.polynomial 12,[244, 243, 18],⟨areaIndex (3,4,5),true,(30933/100000)⟩⟩, .regular ⟨.polynomial 43,[245, 243, 12],⟨areaIndex (3,4,7),true,(291277/1000000)⟩⟩,
   .support 14 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 61] ⟨areaIndex (3,5,7),true,(1977/15625)⟩, .support 15 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [6, 52] ⟨areaIndex (1,2,3),true,(158591/1000000)⟩,
   .regular ⟨.polynomial 16,[0],⟨areaIndex (1,2,5),true,(158591/1000000)⟩⟩, .regular ⟨.polynomial 16,[39],⟨areaIndex (1,2,3),false,(294139/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,3),false,(294139/500000)⟩, ⟨areaIndex (1,2,5),true,(158591/1000000)⟩, ⟨areaIndex (1,2,3),true,(158591/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(1977/15625)⟩, ⟨areaIndex (3,4,7),true,(291277/1000000)⟩, ⟨areaIndex (3,4,5),true,(30933/100000)⟩,
   ⟨areaIndex (2,5,8),true,(163397/500000)⟩, ⟨areaIndex (2,4,8),true,(291277/1000000)⟩, ⟨areaIndex (2,3,5),true,(106469/250000)⟩,
   ⟨areaIndex (1,2,8),true,(29483/100000)⟩, ⟨areaIndex (0,3,5),false,(663329/1000000)⟩, ⟨areaIndex (0,3,4),true,(217397/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 47,[35],⟨areaIndex (0,1,5),false,(141259/500000)⟩⟩, .regular ⟨.polynomial 17,[6],⟨areaIndex (2,3,5),false,(69067/100000)⟩⟩,
   .regular ⟨.polynomial 17,[10],⟨areaIndex (3,4,5),false,(143531/250000)⟩⟩, .regular ⟨.polynomial 18,[37],⟨areaIndex (2,3,4),false,(52351/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[53, 22, 278, 24, 30, 10, 253],⟨areaIndex (5,7,8),true,(127703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[61, 258, 267, 30, 53, 266, 255],⟨areaIndex (3,4,7),true,(74261/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[248, 0, 27, 270, 273, 265, 50],⟨areaIndex (2,7,9),true,(22917/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, false⟩,[249, 257, 38, 270, 20, 250],⟨areaIndex (0,4,8),false,(274131/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[250, 258, 39, 271, 10, 269],⟨areaIndex (2,3,8),true,(7281/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[251, 259, 40, 272, 50, 5],⟨areaIndex (2,4,8),false,(234733/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,5, false⟩,[252, 260, 41, 273, 11, 8, 231],⟨areaIndex (2,5,8),false,(120589/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 5, 269, 29, 292, 57, 27],⟨areaIndex (0,1,7),true,(63801/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(63801/500000)⟩, ⟨areaIndex (2,5,8),false,(120589/250000)⟩, ⟨areaIndex (2,4,8),false,(234733/500000)⟩,
   ⟨areaIndex (2,3,8),true,(7281/31250)⟩, ⟨areaIndex (0,4,8),false,(274131/500000)⟩, ⟨areaIndex (2,7,9),true,(22917/200000)⟩,
   ⟨areaIndex (3,4,7),true,(74261/250000)⟩, ⟨areaIndex (5,7,8),true,(127703/1000000)⟩, ⟨areaIndex (2,3,4),false,(52351/62500)⟩,
   ⟨areaIndex (3,4,5),false,(143531/250000)⟩, ⟨areaIndex (2,3,5),false,(69067/100000)⟩, ⟨areaIndex (0,1,5),false,(141259/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[8, 262, 19, 3, 12, 45],⟨areaIndex (1,2,8),false,(21329/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[9, 263, 20, 4, 15, 255],⟨areaIndex (1,3,8),false,(7288/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[10, 264, 21, 5, 10],⟨areaIndex (2,3,8),false,(453339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[11, 265, 22, 6, 49, 20],⟨areaIndex (4,5,8),true,(125597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[6, 33, 269, 274, 14, 21, 265],⟨areaIndex (3,5,7),false,(33733/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[6, 12, 270, 36, 53, 290, 9],⟨areaIndex (0,4,7),false,(237447/500000)⟩⟩,
   .support 48 ⟨areaIndex (0,2,3), areaIndex (0,2,5), areaIndex (2,3,5), (110889/40000)⟩ [16, 45] ⟨areaIndex (0,2,3),false,(17177/20000)⟩, .regular ⟨.polynomial 45,[281, 36],⟨areaIndex (1,3,4),true,(705127/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[16, 273],⟨areaIndex (3,7,8),false,(118883/500000)⟩⟩, .regular ⟨.polynomial 19,[9, 295, 285],⟨areaIndex (0,1,3),true,(156801/500000)⟩⟩,
   .regular ⟨.polynomial 50,[40, 41, 25],⟨areaIndex (2,3,5),true,(53553/125000)⟩⟩, .regular ⟨.polynomial 20,[281, 16, 268],⟨areaIndex (2,4,9),true,(60117/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(60117/200000)⟩, ⟨areaIndex (2,3,5),true,(53553/125000)⟩, ⟨areaIndex (0,1,3),true,(156801/500000)⟩,
   ⟨areaIndex (3,7,8),false,(118883/500000)⟩, ⟨areaIndex (1,3,4),true,(705127/1000000)⟩, ⟨areaIndex (0,2,3),false,(17177/20000)⟩,
   ⟨areaIndex (0,4,7),false,(237447/500000)⟩, ⟨areaIndex (3,5,7),false,(33733/100000)⟩, ⟨areaIndex (4,5,8),true,(125597/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(453339/1000000)⟩, ⟨areaIndex (1,3,8),false,(7288/15625)⟩, ⟨areaIndex (1,2,8),false,(21329/40000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 21,[43, 277, 19],⟨areaIndex (2,5,8),true,(328419/1000000)⟩⟩, .regular ⟨.polynomial 22,[275, 274, 9],⟨areaIndex (3,4,5),true,(311597/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[28, 60, 27, 287, 24],⟨areaIndex (1,2,4),true,(98321/500000)⟩⟩, .regular ⟨.polynomial 24,[60, 25, 29, 61, 288],⟨areaIndex (1,2,5),false,(567219/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[270, 26, 30, 2, 289],⟨areaIndex (1,3,5),false,(163769/200000)⟩⟩, .regular ⟨.polynomial 26,[45, 3, 302, 9, 272],⟨areaIndex (1,4,5),true,(63837/500000)⟩⟩,
   .regular ⟨.polynomial 4,[273, 251, 303, 291, 4],⟨areaIndex (0,2,4),false,(626519/1000000)⟩⟩, .regular ⟨.polynomial 4,[274, 252, 53, 5, 292],⟨areaIndex (0,4,5),false,(138369/500000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 6, 2, 293, 274],⟨areaIndex (2,4,5),true,(33517/200000)⟩⟩, .regular ⟨.polynomial 27,[275, 254, 3, 294, 7],⟨areaIndex (1,2,4),false,(593917/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[276, 255, 7, 8, 295],⟨areaIndex (1,4,5),false,(153023/500000)⟩⟩, .regular ⟨.polynomial 5,[8, 285, 15, 42, 31],⟨areaIndex (1,4,8),true,(267037/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(267037/1000000)⟩, ⟨areaIndex (1,4,5),false,(153023/500000)⟩, ⟨areaIndex (1,2,4),false,(593917/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(33517/200000)⟩, ⟨areaIndex (0,4,5),false,(138369/500000)⟩, ⟨areaIndex (0,2,4),false,(626519/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(63837/500000)⟩, ⟨areaIndex (1,3,5),false,(163769/200000)⟩, ⟨areaIndex (1,2,5),false,(567219/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(98321/500000)⟩, ⟨areaIndex (3,4,5),true,(311597/1000000)⟩, ⟨areaIndex (2,5,8),true,(328419/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 28,[3, 286, 43, 10, 32],⟨areaIndex (4,5,8),true,(126963/1000000)⟩⟩, .regular ⟨.polynomial 53,[315, 4, 310, 38, 2],⟨areaIndex (0,2,5),true,(99117/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[0, 12, 311, 15, 259],⟨areaIndex (0,3,5),true,(231137/1000000)⟩⟩, .regular ⟨.polynomial 29,[49, 260, 312, 16, 13],⟨areaIndex (0,2,5),false,(261773/500000)⟩⟩,
   .regular ⟨.polynomial 30,[2, 3, 313, 15, 261],⟨areaIndex (0,5,8),true,(70469/500000)⟩⟩, .regular ⟨.polynomial 31,[305, 294, 303, 59, 20],⟨areaIndex (1,2,7),true,(112327/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 291, 17, 292, 27],⟨areaIndex (4,5,8),true,(127127/1000000)⟩⟩, .regular ⟨.polynomial 54,[41, 25, 17, 63, 10, 317, 304],⟨areaIndex (0,5,7),false,(399637/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[56, 14, 305, 322, 55, 45, 15],⟨areaIndex (0,2,4),true,(225351/1000000)⟩⟩, .regular ⟨.polynomial 7,[306, 307, 295, 3, 52, 309, 30],⟨areaIndex (1,4,7),true,(225167/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[24, 304, 57, 4, 62, 64, 288],⟨areaIndex (0,2,7),true,(117047/1000000)⟩⟩, .regular ⟨.polynomial 34,[21, 5, 17, 65, 312, 305, 289],⟨areaIndex (2,5,7),true,(110109/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(110109/1000000)⟩, ⟨areaIndex (0,2,7),true,(117047/1000000)⟩, ⟨areaIndex (1,4,7),true,(225167/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(225351/1000000)⟩, ⟨areaIndex (0,5,7),false,(399637/1000000)⟩, ⟨areaIndex (4,5,8),true,(127127/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(112327/1000000)⟩, ⟨areaIndex (0,5,8),true,(70469/500000)⟩, ⟨areaIndex (0,2,5),false,(261773/500000)⟩,
   ⟨areaIndex (0,3,5),true,(231137/1000000)⟩, ⟨areaIndex (0,2,5),true,(99117/1000000)⟩, ⟨areaIndex (4,5,8),true,(126963/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 8,[28, 301, 298, 6, 311, 306, 286],⟨areaIndex (2,3,7),true,(195217/1000000)⟩⟩, .regular ⟨.polynomial 35,[307, 298, 302, 23, 56, 52, 47],⟨areaIndex (4,7,8),true,(337/3125)⟩⟩,
   .regular ⟨.polynomial 36,[20, 324, 323, 314, 328, 44, 33],⟨areaIndex (0,1,4),true,(142731/1000000)⟩⟩, .regular ⟨.polynomial 37,[6, 300, 324, 42, 13, 301, 272],⟨areaIndex (0,3,8),true,(10589/62500)⟩⟩,
   .regular ⟨.polynomial 38,[64, 9, 13, 59, 14, 302, 50],⟨areaIndex (0,4,8),true,(92197/500000)⟩⟩, .regular ⟨.polynomial 51,[52, 326, 18],⟨areaIndex (0,1,4),false,(123891/250000)⟩⟩,
   .regular ⟨.polynomial 9,[7, 328, 5],⟨areaIndex (0,2,3),true,(25329/62500)⟩⟩, .regular ⟨.polynomial 39,[3, 2, 305],⟨areaIndex (0,3,4),true,(223409/500000)⟩⟩,
   .regular ⟨.polynomial 55,[330, 12, 39],⟨areaIndex (0,3,5),false,(643967/1000000)⟩⟩, .regular ⟨.polynomial 40,[15, 319, 310],⟨areaIndex (1,2,8),true,(298327/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 10, 61],⟨areaIndex (2,3,5),true,(215927/500000)⟩⟩, .regular ⟨.polynomial 41,[317, 312, 9],⟨areaIndex (2,4,8),true,(3673/12500)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(3673/12500)⟩, ⟨areaIndex (2,3,5),true,(215927/500000)⟩, ⟨areaIndex (1,2,8),true,(298327/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(643967/1000000)⟩, ⟨areaIndex (0,3,4),true,(223409/500000)⟩, ⟨areaIndex (0,2,3),true,(25329/62500)⟩,
   ⟨areaIndex (0,1,4),false,(123891/250000)⟩, ⟨areaIndex (0,4,8),true,(92197/500000)⟩, ⟨areaIndex (0,3,8),true,(10589/62500)⟩,
   ⟨areaIndex (0,1,4),true,(142731/1000000)⟩, ⟨areaIndex (4,7,8),true,(337/3125)⟩, ⟨areaIndex (2,3,7),true,(195217/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 42,[12, 313, 55],⟨areaIndex (2,5,8),true,(82703/250000)⟩⟩, .regular ⟨.polynomial 12,[311, 310, 18],⟨areaIndex (3,4,5),true,(313127/1000000)⟩⟩,
   .support 14 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [56, 59] ⟨areaIndex (3,5,7),true,(65169/500000)⟩, .support 15 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [5, 49] ⟨areaIndex (1,2,3),true,(81153/500000)⟩,
   .regular ⟨.polynomial 16,[0],⟨areaIndex (1,2,5),true,(81153/500000)⟩⟩, .regular ⟨.polynomial 16,[37],⟨areaIndex (1,2,3),false,(567219/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[34],⟨areaIndex (0,1,5),false,(138369/500000)⟩⟩, .regular ⟨.polynomial 17,[5],⟨areaIndex (2,3,5),false,(686873/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[9],⟨areaIndex (3,4,5),false,(284073/500000)⟩⟩, .regular ⟨.polynomial 18,[36],⟨areaIndex (2,3,4),false,(166483/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[51, 21, 344, 23, 29, 9, 319],⟨areaIndex (5,7,8),true,(129647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[58, 324, 333, 29, 51, 332, 321],⟨areaIndex (3,4,7),true,(304581/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(304581/1000000)⟩, ⟨areaIndex (5,7,8),true,(129647/1000000)⟩, ⟨areaIndex (2,3,4),false,(166483/200000)⟩,
   ⟨areaIndex (3,4,5),false,(284073/500000)⟩, ⟨areaIndex (2,3,5),false,(686873/1000000)⟩, ⟨areaIndex (0,1,5),false,(138369/500000)⟩,
   ⟨areaIndex (1,2,3),false,(567219/1000000)⟩, ⟨areaIndex (1,2,5),true,(81153/500000)⟩, ⟨areaIndex (1,2,3),true,(81153/500000)⟩,
   ⟨areaIndex (3,5,7),true,(65169/500000)⟩, ⟨areaIndex (3,4,5),true,(313127/1000000)⟩, ⟨areaIndex (2,5,8),true,(82703/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[314, 0, 26, 336, 339, 331, 48],⟨areaIndex (2,7,9),true,(57293/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, false⟩,[315, 323, 37, 336, 19, 316],⟨areaIndex (0,4,8),false,(273667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[316, 324, 38, 337, 10, 335],⟨areaIndex (2,3,8),true,(233379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[317, 325, 39, 338, 48, 5],⟨areaIndex (2,4,8),false,(18629/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,5, false⟩,[318, 326, 40, 339, 11, 8, 297],⟨areaIndex (2,5,8),false,(59969/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 5, 335, 28, 358, 55, 26],⟨areaIndex (0,1,7),true,(129309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[8, 328, 18, 3, 12, 44],⟨areaIndex (1,2,8),false,(518139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[9, 329, 19, 4, 15, 321],⟨areaIndex (1,3,8),false,(46059/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[10, 330, 20, 5, 10],⟨areaIndex (2,3,8),false,(17823/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[11, 331, 21, 6, 48, 19],⟨areaIndex (4,5,8),true,(16157/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[6, 32, 335, 340, 14, 20, 331],⟨areaIndex (3,5,7),false,(331453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[6, 12, 336, 35, 52, 356, 9],⟨areaIndex (0,4,7),false,(468867/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(468867/1000000)⟩, ⟨areaIndex (3,5,7),false,(331453/1000000)⟩, ⟨areaIndex (4,5,8),true,(16157/125000)⟩,
   ⟨areaIndex (2,3,8),false,(17823/40000)⟩, ⟨areaIndex (1,3,8),false,(46059/100000)⟩, ⟨areaIndex (1,2,8),false,(518139/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(129309/1000000)⟩, ⟨areaIndex (2,5,8),false,(59969/125000)⟩, ⟨areaIndex (2,4,8),false,(18629/40000)⟩,
   ⟨areaIndex (2,3,8),true,(233379/1000000)⟩, ⟨areaIndex (0,4,8),false,(273667/500000)⟩, ⟨areaIndex (2,7,9),true,(57293/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,1,4, false⟩,[7, 13, 337, 36, 50, 54, 322],⟨areaIndex (1,4,7),false,(437609/1000000)⟩⟩, .support 48 ⟨areaIndex (0,2,3), areaIndex (0,2,5), areaIndex (2,3,5), (110889/40000)⟩ [17, 45] ⟨areaIndex (0,2,3),false,(423397/500000)⟩,
   .regular ⟨.polynomial 45,[348, 36],⟨areaIndex (1,3,4),true,(70769/100000)⟩⟩, .regular ⟨.polynomial 0,[17, 340],⟨areaIndex (3,7,8),false,(46513/200000)⟩⟩,
   .regular ⟨.polynomial 19,[10, 362, 352],⟨areaIndex (0,1,3),true,(315309/1000000)⟩⟩, .regular ⟨.polynomial 50,[40, 41, 26],⟨areaIndex (2,3,5),true,(27229/62500)⟩⟩,
   .regular ⟨.polynomial 20,[348, 17, 335],⟨areaIndex (2,4,9),true,(150293/500000)⟩⟩, .regular ⟨.polynomial 21,[43, 344, 20],⟨areaIndex (2,5,8),true,(83189/250000)⟩⟩,
   .regular ⟨.polynomial 22,[342, 341, 10],⟨areaIndex (3,4,5),true,(39407/125000)⟩⟩, .regular ⟨.polynomial 24,[59, 25, 29, 60, 354],⟨areaIndex (1,2,5),false,(4389/8000)⟩⟩,
   .regular ⟨.polynomial 56,[29, 34, 36, 61, 17],⟨areaIndex (1,2,4),true,(10181/50000)⟩⟩, .regular ⟨.polynomial 25,[337, 27, 31, 2, 356],⟨areaIndex (1,3,5),false,(202857/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,5),false,(202857/250000)⟩, ⟨areaIndex (1,2,4),true,(10181/50000)⟩, ⟨areaIndex (1,2,5),false,(4389/8000)⟩,
   ⟨areaIndex (3,4,5),true,(39407/125000)⟩, ⟨areaIndex (2,5,8),true,(83189/250000)⟩, ⟨areaIndex (2,4,9),true,(150293/500000)⟩,
   ⟨areaIndex (2,3,5),true,(27229/62500)⟩, ⟨areaIndex (0,1,3),true,(315309/1000000)⟩, ⟨areaIndex (3,7,8),false,(46513/200000)⟩,
   ⟨areaIndex (1,3,4),true,(70769/100000)⟩, ⟨areaIndex (0,2,3),false,(423397/500000)⟩, ⟨areaIndex (1,4,7),false,(437609/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 26,[45, 3, 369, 9, 339],⟨areaIndex (1,4,5),true,(26107/200000)⟩⟩, .regular ⟨.polynomial 4,[340, 318, 370, 358, 4],⟨areaIndex (0,2,4),false,(38703/62500)⟩⟩,
   .regular ⟨.polynomial 27,[3, 5, 1, 359, 340],⟨areaIndex (2,4,5),true,(17307/100000)⟩⟩, .regular ⟨.polynomial 27,[341, 320, 2, 360, 6],⟨areaIndex (1,2,4),false,(290363/500000)⟩⟩,
   .regular ⟨.polynomial 27,[342, 321, 5, 7, 361],⟨areaIndex (1,4,5),false,(301839/1000000)⟩⟩, .regular ⟨.polynomial 5,[6, 351, 14, 41, 31],⟨areaIndex (1,4,8),true,(272561/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 352, 42, 9, 32],⟨areaIndex (4,5,8),true,(6531/50000)⟩⟩, .regular ⟨.polynomial 53,[381, 4, 376, 38, 2],⟨areaIndex (0,2,5),true,(103333/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[0, 11, 377, 14, 325],⟨areaIndex (0,3,5),true,(119433/500000)⟩⟩, .regular ⟨.polynomial 29,[48, 326, 378, 15, 12],⟨areaIndex (0,2,5),false,(24827/50000)⟩⟩,
   .regular ⟨.polynomial 30,[2, 3, 379, 14, 327],⟨areaIndex (0,5,8),true,(3631/25000)⟩⟩, .regular ⟨.polynomial 31,[371, 360, 369, 58, 19],⟨areaIndex (1,2,7),true,(57627/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(57627/500000)⟩, ⟨areaIndex (0,5,8),true,(3631/25000)⟩, ⟨areaIndex (0,2,5),false,(24827/50000)⟩,
   ⟨areaIndex (0,3,5),true,(119433/500000)⟩, ⟨areaIndex (0,2,5),true,(103333/1000000)⟩, ⟨areaIndex (4,5,8),true,(6531/50000)⟩,
   ⟨areaIndex (1,4,8),true,(272561/1000000)⟩, ⟨areaIndex (1,4,5),false,(301839/1000000)⟩, ⟨areaIndex (1,2,4),false,(290363/500000)⟩,
   ⟨areaIndex (2,4,5),true,(17307/100000)⟩, ⟨areaIndex (0,2,4),false,(38703/62500)⟩, ⟨areaIndex (1,4,5),true,(26107/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 6,[48, 357, 16, 358, 27],⟨areaIndex (4,5,8),true,(65391/500000)⟩⟩, .regular ⟨.polynomial 54,[41, 25, 16, 62, 10, 383, 370],⟨areaIndex (0,5,7),false,(38769/100000)⟩⟩,
   .regular ⟨.polynomial 32,[55, 13, 371, 388, 54, 45, 14],⟨areaIndex (0,2,4),true,(234111/1000000)⟩⟩, .regular ⟨.polynomial 7,[372, 373, 361, 3, 51, 375, 26],⟨areaIndex (2,3,8),true,(234427/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[23, 370, 56, 4, 61, 63, 354],⟨areaIndex (0,2,7),true,(4861/40000)⟩⟩, .regular ⟨.polynomial 34,[20, 5, 16, 64, 378, 371, 355],⟨areaIndex (2,5,7),true,(112373/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[27, 367, 364, 6, 377, 372, 352],⟨areaIndex (2,3,7),true,(39239/200000)⟩⟩, .regular ⟨.polynomial 35,[373, 364, 368, 22, 55, 52, 47],⟨areaIndex (4,7,8),true,(55517/500000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 390, 389, 380, 394, 44, 33],⟨areaIndex (0,1,4),true,(7409/50000)⟩⟩, .regular ⟨.polynomial 37,[6, 366, 390, 5, 13, 367, 338],⟨areaIndex (0,3,8),true,(173803/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[63, 9, 13, 58, 14, 368, 50],⟨areaIndex (0,4,8),true,(193339/1000000)⟩⟩, .regular ⟨.polynomial 51,[52, 392, 18],⟨areaIndex (0,1,4),false,(485577/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(485577/1000000)⟩, ⟨areaIndex (0,4,8),true,(193339/1000000)⟩, ⟨areaIndex (0,3,8),true,(173803/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(7409/50000)⟩, ⟨areaIndex (4,7,8),true,(55517/500000)⟩, ⟨areaIndex (2,3,7),true,(39239/200000)⟩,
   ⟨areaIndex (2,5,7),true,(112373/1000000)⟩, ⟨areaIndex (0,2,7),true,(4861/40000)⟩, ⟨areaIndex (2,3,8),true,(234427/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(234111/1000000)⟩, ⟨areaIndex (0,5,7),false,(38769/100000)⟩, ⟨areaIndex (4,5,8),true,(65391/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 9,[7, 394, 5],⟨areaIndex (0,2,3),true,(2567/6250)⟩⟩, .regular ⟨.polynomial 39,[3, 2, 371],⟨areaIndex (0,3,4),true,(230071/500000)⟩⟩,
   .regular ⟨.polynomial 55,[396, 12, 39],⟨areaIndex (0,3,5),false,(626143/1000000)⟩⟩, .regular ⟨.polynomial 40,[15, 385, 376],⟨areaIndex (1,2,8),true,(150627/500000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 10, 61],⟨areaIndex (2,3,5),true,(219453/500000)⟩⟩, .regular ⟨.polynomial 41,[383, 378, 9],⟨areaIndex (2,4,8),true,(148517/500000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 379, 55],⟨areaIndex (2,5,8),true,(16751/50000)⟩⟩, .regular ⟨.polynomial 12,[377, 376, 18],⟨areaIndex (3,4,5),true,(158391/500000)⟩⟩,
   .support 14 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [56, 59] ⟨areaIndex (3,5,7),true,(5417/40000)⟩, .support 15 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [5, 49] ⟨areaIndex (1,2,3),true,(165619/1000000)⟩,
   .regular ⟨.polynomial 16,[0],⟨areaIndex (1,2,5),true,(165619/1000000)⟩⟩, .regular ⟨.polynomial 16,[37],⟨areaIndex (1,2,3),false,(4389/8000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,3),false,(4389/8000)⟩, ⟨areaIndex (1,2,5),true,(165619/1000000)⟩, ⟨areaIndex (1,2,3),true,(165619/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(5417/40000)⟩, ⟨areaIndex (3,4,5),true,(158391/500000)⟩, ⟨areaIndex (2,5,8),true,(16751/50000)⟩,
   ⟨areaIndex (2,4,8),true,(148517/500000)⟩, ⟨areaIndex (2,3,5),true,(219453/500000)⟩, ⟨areaIndex (1,2,8),true,(150627/500000)⟩,
   ⟨areaIndex (0,3,5),false,(626143/1000000)⟩, ⟨areaIndex (0,3,4),true,(230071/500000)⟩, ⟨areaIndex (0,2,3),true,(2567/6250)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 17,[4],⟨areaIndex (2,3,5),false,(341609/500000)⟩⟩, .regular ⟨.polynomial 17,[8],⟨areaIndex (3,4,5),false,(280547/500000)⟩⟩,
   .regular ⟨.polynomial 18,[35],⟨areaIndex (2,3,4),false,(82693/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[49, 20, 409, 22, 28, 8, 384],⟨areaIndex (5,7,8),true,(131683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[57, 389, 398, 28, 49, 397, 386],⟨areaIndex (3,4,7),true,(155601/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, false⟩,[379, 387, 35, 400, 17, 380],⟨areaIndex (0,4,8),false,(109259/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[380, 388, 36, 401, 43, 3],⟨areaIndex (2,4,8),false,(115449/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,5, false⟩,[381, 389, 37, 402, 8, 6, 360],⟨areaIndex (2,5,8),false,(477273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 3, 398, 25, 421, 51, 23],⟨areaIndex (0,1,7),true,(131093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[6, 391, 15, 29, 9, 41],⟨areaIndex (1,2,8),false,(100777/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[7, 392, 16, 30, 12, 384],⟨areaIndex (1,3,8),false,(226943/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[8, 393, 17, 31, 8],⟨areaIndex (2,3,8),false,(13653/31250)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(13653/31250)⟩, ⟨areaIndex (1,3,8),false,(226943/500000)⟩, ⟨areaIndex (1,2,8),false,(100777/200000)⟩,
   ⟨areaIndex (0,1,7),true,(131093/1000000)⟩, ⟨areaIndex (2,5,8),false,(477273/1000000)⟩, ⟨areaIndex (2,4,8),false,(115449/250000)⟩,
   ⟨areaIndex (0,4,8),false,(109259/200000)⟩, ⟨areaIndex (3,4,7),true,(155601/500000)⟩, ⟨areaIndex (5,7,8),true,(131683/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(82693/100000)⟩, ⟨areaIndex (3,4,5),false,(280547/500000)⟩, ⟨areaIndex (2,3,5),false,(341609/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[9, 394, 18, 32, 45, 16],⟨areaIndex (4,5,8),true,(33313/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[6, 29, 398, 403, 12, 17, 394],⟨areaIndex (3,5,7),false,(32551/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[6, 10, 399, 32, 48, 419, 8],⟨areaIndex (0,4,7),false,(92657/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,4, false⟩,[7, 11, 400, 33, 47, 50, 385],⟨areaIndex (1,4,7),false,(214193/500000)⟩⟩,
   .support 48 ⟨areaIndex (0,2,3), areaIndex (0,2,5), areaIndex (2,3,5), (110889/40000)⟩ [15, 42] ⟨areaIndex (0,2,3),false,(208073/250000)⟩, .regular ⟨.polynomial 45,[411, 33],⟨areaIndex (1,3,4),true,(177721/250000)⟩⟩,
   .regular ⟨.polynomial 0,[15, 403],⟨areaIndex (3,7,8),false,(5677/25000)⟩⟩, .regular ⟨.polynomial 19,[10, 425, 415],⟨areaIndex (0,1,3),true,(317093/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[37, 38, 23],⟨areaIndex (2,3,5),true,(443993/1000000)⟩⟩, .regular ⟨.polynomial 21,[39, 406, 17],⟨areaIndex (2,5,8),true,(10533/31250)⟩⟩,
   .regular ⟨.polynomial 22,[404, 403, 9],⟨areaIndex (3,4,5),true,(79813/250000)⟩⟩, .regular ⟨.polynomial 24,[55, 22, 25, 56, 416],⟨areaIndex (1,2,5),false,(265201/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,5),false,(265201/500000)⟩, ⟨areaIndex (3,4,5),true,(79813/250000)⟩, ⟨areaIndex (2,5,8),true,(10533/31250)⟩,
   ⟨areaIndex (2,3,5),true,(443993/1000000)⟩, ⟨areaIndex (0,1,3),true,(317093/1000000)⟩, ⟨areaIndex (3,7,8),false,(5677/25000)⟩,
   ⟨areaIndex (1,3,4),true,(177721/250000)⟩, ⟨areaIndex (0,2,3),false,(208073/250000)⟩, ⟨areaIndex (1,4,7),false,(214193/500000)⟩,
   ⟨areaIndex (0,4,7),false,(92657/200000)⟩, ⟨areaIndex (3,5,7),false,(32551/100000)⟩, ⟨areaIndex (4,5,8),true,(33313/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 56,[25, 30, 32, 57, 16],⟨areaIndex (1,2,4),true,(42463/200000)⟩⟩, .regular ⟨.polynomial 25,[399, 24, 27, 2, 418],⟨areaIndex (1,3,5),false,(804259/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[41, 3, 431, 8, 401],⟨areaIndex (1,4,5),true,(66803/500000)⟩⟩, .regular ⟨.polynomial 27,[2, 4, 0, 420, 401],⟨areaIndex (2,4,5),true,(89733/500000)⟩⟩,
   .regular ⟨.polynomial 27,[402, 381, 1, 421, 5],⟨areaIndex (1,2,4),false,(566781/1000000)⟩⟩, .regular ⟨.polynomial 27,[403, 382, 4, 6, 422],⟨areaIndex (1,4,5),false,(296667/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[5, 412, 12, 36, 27],⟨areaIndex (1,4,8),true,(69807/250000)⟩⟩, .regular ⟨.polynomial 28,[3, 413, 37, 8, 28],⟨areaIndex (4,5,8),true,(134859/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[442, 4, 437, 33, 2],⟨areaIndex (0,2,5),true,(54089/500000)⟩⟩, .regular ⟨.polynomial 29,[0, 10, 438, 12, 386],⟨areaIndex (0,3,5),true,(247801/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[43, 387, 439, 13, 11],⟨areaIndex (0,2,5),false,(94163/200000)⟩⟩, .regular ⟨.polynomial 30,[2, 3, 440, 13, 388],⟨areaIndex (0,5,8),true,(75057/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(75057/500000)⟩, ⟨areaIndex (0,2,5),false,(94163/200000)⟩, ⟨areaIndex (0,3,5),true,(247801/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(54089/500000)⟩, ⟨areaIndex (4,5,8),true,(134859/1000000)⟩, ⟨areaIndex (1,4,8),true,(69807/250000)⟩,
   ⟨areaIndex (1,4,5),false,(296667/1000000)⟩, ⟨areaIndex (1,2,4),false,(566781/1000000)⟩, ⟨areaIndex (2,4,5),true,(89733/500000)⟩,
   ⟨areaIndex (1,4,5),true,(66803/500000)⟩, ⟨areaIndex (1,3,5),false,(804259/1000000)⟩, ⟨areaIndex (1,2,4),true,(42463/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 31,[432, 421, 430, 53, 17],⟨areaIndex (1,2,7),true,(118439/1000000)⟩⟩, .regular ⟨.polynomial 57,[432, 422, 431, 57, 27],⟨areaIndex (3,7,8),true,(94761/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[44, 419, 16, 420, 26],⟨areaIndex (4,5,8),true,(5399/40000)⟩⟩, .regular ⟨.polynomial 54,[38, 24, 16, 58, 11, 445, 432],⟨areaIndex (0,5,7),false,(75227/200000)⟩⟩,
   .regular ⟨.polynomial 32,[51, 13, 433, 450, 50, 41, 14],⟨areaIndex (0,2,4),true,(60809/250000)⟩⟩, .regular ⟨.polynomial 7,[434, 435, 423, 4, 47, 437, 25],⟨areaIndex (2,3,8),true,(240859/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[22, 432, 52, 5, 57, 59, 416],⟨areaIndex (0,2,7),true,(126417/1000000)⟩⟩, .regular ⟨.polynomial 34,[20, 6, 16, 60, 440, 433, 417],⟨areaIndex (2,5,7),true,(114841/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[26, 429, 426, 7, 439, 434, 414],⟨areaIndex (2,3,7),true,(19733/100000)⟩⟩, .regular ⟨.polynomial 35,[435, 426, 430, 22, 51, 48, 44],⟨areaIndex (4,7,8),true,(7187/62500)⟩⟩,
   .regular ⟨.polynomial 36,[19, 452, 451, 442, 456, 41, 32],⟨areaIndex (0,1,4),true,(76827/500000)⟩⟩, .regular ⟨.polynomial 37,[6, 428, 452, 5, 14, 429, 400],⟨areaIndex (0,3,8),true,(45001/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(45001/250000)⟩, ⟨areaIndex (0,1,4),true,(76827/500000)⟩, ⟨areaIndex (4,7,8),true,(7187/62500)⟩,
   ⟨areaIndex (2,3,7),true,(19733/100000)⟩, ⟨areaIndex (2,5,7),true,(114841/1000000)⟩, ⟨areaIndex (0,2,7),true,(126417/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(240859/1000000)⟩, ⟨areaIndex (0,2,4),true,(60809/250000)⟩, ⟨areaIndex (0,5,7),false,(75227/200000)⟩,
   ⟨areaIndex (4,5,8),true,(5399/40000)⟩, ⟨areaIndex (3,7,8),true,(94761/1000000)⟩, ⟨areaIndex (1,2,7),true,(118439/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 38,[59, 9, 14, 54, 15, 430, 47],⟨areaIndex (0,4,8),true,(203599/1000000)⟩⟩, .regular ⟨.polynomial 9,[6, 455, 4],⟨areaIndex (0,2,3),true,(416747/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[2, 1, 432],⟨areaIndex (0,3,4),true,(476603/1000000)⟩⟩, .regular ⟨.polynomial 55,[457, 11, 37],⟨areaIndex (0,3,5),false,(121729/200000)⟩⟩,
   .regular ⟨.polynomial 40,[15, 446, 437],⟨areaIndex (1,2,8),true,(304439/1000000)⟩⟩, .regular ⟨.polynomial 58,[449, 447, 15],⟨areaIndex (1,3,8),true,(280761/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 10, 57],⟨areaIndex (2,3,5),true,(111899/250000)⟩⟩, .regular ⟨.polynomial 41,[445, 440, 9],⟨areaIndex (2,4,8),true,(4703/15625)⟩⟩,
   .regular ⟨.polynomial 42,[12, 441, 52],⟨areaIndex (2,5,8),true,(84881/250000)⟩⟩, .regular ⟨.polynomial 12,[439, 438, 18],⟨areaIndex (3,4,5),true,(12839/40000)⟩⟩,
   .support 14 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [53, 56] ⟨areaIndex (3,5,7),true,(70257/500000)⟩, .support 15 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [6, 48] ⟨areaIndex (1,2,3),true,(33873/200000)⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(33873/200000)⟩, ⟨areaIndex (3,5,7),true,(70257/500000)⟩, ⟨areaIndex (3,4,5),true,(12839/40000)⟩,
   ⟨areaIndex (2,5,8),true,(84881/250000)⟩, ⟨areaIndex (2,4,8),true,(4703/15625)⟩, ⟨areaIndex (2,3,5),true,(111899/250000)⟩,
   ⟨areaIndex (1,3,8),true,(280761/1000000)⟩, ⟨areaIndex (1,2,8),true,(304439/1000000)⟩, ⟨areaIndex (0,3,5),false,(121729/200000)⟩,
   ⟨areaIndex (0,3,4),true,(476603/1000000)⟩, ⟨areaIndex (0,2,3),true,(416747/1000000)⟩, ⟨areaIndex (0,4,8),true,(203599/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 16,[0],⟨areaIndex (1,2,5),true,(33873/200000)⟩⟩, .regular ⟨.polynomial 16,[37],⟨areaIndex (1,2,3),false,(265201/500000)⟩⟩,
   .regular ⟨.polynomial 17,[4],⟨areaIndex (2,3,5),false,(27161/40000)⟩⟩, .regular ⟨.polynomial 17,[8],⟨areaIndex (3,4,5),false,(138101/250000)⟩⟩,
   .regular ⟨.polynomial 18,[36],⟨areaIndex (2,3,4),false,(410267/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[48, 20, 471, 22, 29, 8, 446],⟨areaIndex (5,7,8),true,(134087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[56, 451, 460, 29, 48, 459, 448],⟨areaIndex (3,4,7),true,(79491/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,8, false⟩,[57, 452, 461, 30, 13, 25],⟨areaIndex (3,7,8),true,(96273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,4, false⟩,[442, 450, 37, 14, 442],⟨areaIndex (1,4,8),false,(26029/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[443, 451, 38, 15, 44, 4],⟨areaIndex (2,4,8),false,(455541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,5, false⟩,[444, 452, 39, 16, 9, 7, 423],⟨areaIndex (2,5,8),false,(4737/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 4, 461, 26, 484, 51, 24],⟨areaIndex (0,1,7),true,(26597/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(26597/200000)⟩, ⟨areaIndex (2,5,8),false,(4737/10000)⟩, ⟨areaIndex (2,4,8),false,(455541/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(26029/50000)⟩, ⟨areaIndex (3,7,8),true,(96273/1000000)⟩, ⟨areaIndex (3,4,7),true,(79491/250000)⟩,
   ⟨areaIndex (5,7,8),true,(134087/1000000)⟩, ⟨areaIndex (2,3,4),false,(410267/500000)⟩, ⟨areaIndex (3,4,5),false,(138101/250000)⟩,
   ⟨areaIndex (2,3,5),false,(27161/40000)⟩, ⟨areaIndex (1,2,3),false,(265201/500000)⟩, ⟨areaIndex (1,2,5),true,(33873/200000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[7, 454, 16, 30, 10, 43],⟨areaIndex (1,2,8),false,(489197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[8, 455, 17, 31, 13, 447],⟨areaIndex (1,3,8),false,(222857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[9, 456, 18, 32, 9],⟨areaIndex (2,3,8),false,(213271/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[10, 457, 19, 33, 47, 17],⟨areaIndex (4,5,8),true,(69041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[6, 30, 461, 466, 13, 18, 457],⟨areaIndex (3,5,7),false,(158631/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,4, false⟩,[6, 11, 462, 33, 48, 50, 8],⟨areaIndex (1,4,7),false,(104519/250000)⟩⟩,
   .support 48 ⟨areaIndex (0,2,3), areaIndex (0,2,5), areaIndex (2,3,5), (110889/40000)⟩ [15, 43] ⟨areaIndex (0,2,3),false,(408969/500000)⟩, .regular ⟨.polynomial 45,[473, 33],⟨areaIndex (1,3,4),true,(357421/500000)⟩⟩,
   .regular ⟨.polynomial 0,[465, 12],⟨areaIndex (2,3,4),true,(696123/1000000)⟩⟩, .regular ⟨.polynomial 0,[16, 466],⟨areaIndex (3,7,8),false,(55171/250000)⟩⟩,
   .regular ⟨.polynomial 19,[10, 488, 478],⟨areaIndex (0,1,3),true,(63797/200000)⟩⟩, .regular ⟨.polynomial 59,[479, 477, 15],⟨areaIndex (1,3,8),true,(282273/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(282273/1000000)⟩, ⟨areaIndex (0,1,3),true,(63797/200000)⟩, ⟨areaIndex (3,7,8),false,(55171/250000)⟩,
   ⟨areaIndex (2,3,4),true,(696123/1000000)⟩, ⟨areaIndex (1,3,4),true,(357421/500000)⟩, ⟨areaIndex (0,2,3),false,(408969/500000)⟩,
   ⟨areaIndex (1,4,7),false,(104519/250000)⟩, ⟨areaIndex (3,5,7),false,(158631/500000)⟩, ⟨areaIndex (4,5,8),true,(69041/500000)⟩,
   ⟨areaIndex (2,3,8),false,(213271/500000)⟩, ⟨areaIndex (1,3,8),false,(222857/500000)⟩, ⟨areaIndex (1,2,8),false,(489197/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 50,[39, 40, 25],⟨areaIndex (2,3,5),true,(90537/200000)⟩⟩, .regular ⟨.polynomial 21,[41, 470, 19],⟨areaIndex (2,5,8),true,(42741/125000)⟩⟩,
   .regular ⟨.polynomial 22,[468, 467, 10],⟨areaIndex (3,4,5),true,(162041/500000)⟩⟩, .regular ⟨.polynomial 24,[58, 24, 27, 59, 6],⟨areaIndex (1,2,5),false,(509197/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[27, 32, 35, 60, 17],⟨areaIndex (1,2,4),true,(44591/200000)⟩⟩, .regular ⟨.polynomial 25,[463, 26, 29, 2, 8],⟨areaIndex (1,3,5),false,(793527/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[43, 3, 495, 10, 465],⟨areaIndex (1,4,5),true,(136973/1000000)⟩⟩, .regular ⟨.polynomial 27,[2, 4, 0, 10, 465],⟨areaIndex (2,4,5),true,(93703/500000)⟩⟩,
   .regular ⟨.polynomial 27,[466, 445, 1, 11, 5],⟨areaIndex (1,2,4),false,(275113/500000)⟩⟩, .regular ⟨.polynomial 27,[467, 446, 4, 6, 12],⟨areaIndex (1,4,5),false,(57867/200000)⟩⟩,
   .regular ⟨.polynomial 5,[5, 476, 14, 38, 29],⟨areaIndex (1,4,8),true,(287491/1000000)⟩⟩, .regular ⟨.polynomial 28,[3, 477, 39, 8, 30],⟨areaIndex (4,5,8),true,(140121/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(140121/1000000)⟩, ⟨areaIndex (1,4,8),true,(287491/1000000)⟩, ⟨areaIndex (1,4,5),false,(57867/200000)⟩,
   ⟨areaIndex (1,2,4),false,(275113/500000)⟩, ⟨areaIndex (2,4,5),true,(93703/500000)⟩, ⟨areaIndex (1,4,5),true,(136973/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(793527/1000000)⟩, ⟨areaIndex (1,2,4),true,(44591/200000)⟩, ⟨areaIndex (1,2,5),false,(509197/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(162041/500000)⟩, ⟨areaIndex (2,5,8),true,(42741/125000)⟩, ⟨areaIndex (2,3,5),true,(90537/200000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 53,[506, 4, 501, 35, 2],⟨areaIndex (0,2,5),true,(4587/40000)⟩⟩, .regular ⟨.polynomial 29,[0, 10, 502, 12, 450],⟨areaIndex (0,3,5),true,(32379/125000)⟩⟩,
   .regular ⟨.polynomial 29,[46, 451, 503, 13, 11],⟨areaIndex (0,2,5),false,(222391/500000)⟩⟩, .regular ⟨.polynomial 30,[2, 3, 504, 13, 452],⟨areaIndex (0,5,8),true,(15643/100000)⟩⟩,
   .regular ⟨.polynomial 31,[496, 485, 494, 55, 18],⟨areaIndex (1,2,7),true,(2447/20000)⟩⟩, .regular ⟨.polynomial 57,[17, 486, 495, 59, 28],⟨areaIndex (3,7,8),true,(99451/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[46, 483, 16, 484, 27],⟨areaIndex (4,5,8),true,(140177/1000000)⟩⟩, .regular ⟨.polynomial 32,[53, 12, 22, 513, 52, 42, 13],⟨areaIndex (0,2,4),true,(255243/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[23, 498, 486, 3, 48, 500, 26],⟨areaIndex (2,3,8),true,(124511/500000)⟩⟩, .regular ⟨.polynomial 33,[22, 495, 54, 4, 58, 60, 479],⟨areaIndex (0,2,7),true,(66137/500000)⟩⟩,
   .regular ⟨.polynomial 34,[19, 5, 15, 61, 503, 496, 480],⟨areaIndex (2,5,7),true,(11781/100000)⟩⟩, .regular ⟨.polynomial 8,[27, 492, 489, 6, 23, 497, 38],⟨areaIndex (2,3,7),true,(49997/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(49997/250000)⟩, ⟨areaIndex (2,5,7),true,(11781/100000)⟩, ⟨areaIndex (0,2,7),true,(66137/500000)⟩,
   ⟨areaIndex (2,3,8),true,(124511/500000)⟩, ⟨areaIndex (0,2,4),true,(255243/1000000)⟩, ⟨areaIndex (4,5,8),true,(140177/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(99451/1000000)⟩, ⟨areaIndex (1,2,7),true,(2447/20000)⟩, ⟨areaIndex (0,5,8),true,(15643/100000)⟩,
   ⟨areaIndex (0,2,5),false,(222391/500000)⟩, ⟨areaIndex (0,3,5),true,(32379/125000)⟩, ⟨areaIndex (0,2,5),true,(4587/40000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 35,[498, 489, 493, 21, 52, 49, 45],⟨areaIndex (4,7,8),true,(119409/1000000)⟩⟩, .regular ⟨.polynomial 36,[18, 515, 514, 505, 519, 42, 32],⟨areaIndex (0,1,4),true,(80309/500000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 491, 515, 5, 13, 492, 463],⟨areaIndex (0,3,8),true,(188109/1000000)⟩⟩, .regular ⟨.polynomial 38,[61, 8, 13, 55, 14, 493, 48],⟨areaIndex (0,4,8),true,(2707/12500)⟩⟩,
   .regular ⟨.polynomial 9,[6, 518, 4],⟨areaIndex (0,2,3),true,(212631/500000)⟩⟩, .regular ⟨.polynomial 39,[2, 1, 495],⟨areaIndex (0,3,4),true,(497669/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 508, 499],⟨areaIndex (1,2,8),true,(6167/20000)⟩⟩, .regular ⟨.polynomial 58,[511, 509, 13],⟨areaIndex (1,3,8),true,(285451/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[8, 9, 57],⟨areaIndex (2,3,5),true,(57289/125000)⟩⟩, .regular ⟨.polynomial 41,[507, 502, 8],⟨areaIndex (2,4,8),true,(305409/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 503, 52],⟨areaIndex (2,5,8),true,(344897/1000000)⟩⟩, .regular ⟨.polynomial 12,[501, 500, 16],⟨areaIndex (3,4,5),true,(326177/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(326177/1000000)⟩, ⟨areaIndex (2,5,8),true,(344897/1000000)⟩, ⟨areaIndex (2,4,8),true,(305409/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(57289/125000)⟩, ⟨areaIndex (1,3,8),true,(285451/1000000)⟩, ⟨areaIndex (1,2,8),true,(6167/20000)⟩,
   ⟨areaIndex (0,3,4),true,(497669/1000000)⟩, ⟨areaIndex (0,2,3),true,(212631/500000)⟩, ⟨areaIndex (0,4,8),true,(2707/12500)⟩,
   ⟨areaIndex (0,3,8),true,(188109/1000000)⟩, ⟨areaIndex (0,1,4),true,(80309/500000)⟩, ⟨areaIndex (4,7,8),true,(119409/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.support 14 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [53, 56] ⟨areaIndex (3,5,7),true,(36567/250000)⟩, .support 15 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [6, 47] ⟨areaIndex (1,2,3),true,(43501/250000)⟩,
   .regular ⟨.polynomial 16,[0],⟨areaIndex (1,2,5),true,(43501/250000)⟩⟩, .regular ⟨.polynomial 16,[35],⟨areaIndex (1,2,3),false,(509197/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[4],⟨areaIndex (2,3,5),false,(673823/1000000)⟩⟩, .regular ⟨.polynomial 17,[8],⟨areaIndex (3,4,5),false,(67711/125000)⟩⟩,
   .regular ⟨.polynomial 18,[45],⟨areaIndex (2,4,5),false,(303877/1000000)⟩⟩, .regular ⟨.polynomial 18,[35],⟨areaIndex (2,3,4),false,(406297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[49, 20, 534, 22, 28, 9, 509],⟨areaIndex (5,7,8),true,(137149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[56, 514, 523, 28, 49, 48, 511],⟨areaIndex (3,4,7),true,(162937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,8, false⟩,[57, 515, 524, 29, 14, 25],⟨areaIndex (3,7,8),true,(101607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,4, false⟩,[505, 513, 36, 15, 505],⟨areaIndex (1,4,8),false,(51589/100000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(51589/100000)⟩, ⟨areaIndex (3,7,8),true,(101607/1000000)⟩, ⟨areaIndex (3,4,7),true,(162937/500000)⟩,
   ⟨areaIndex (5,7,8),true,(137149/1000000)⟩, ⟨areaIndex (2,3,4),false,(406297/500000)⟩, ⟨areaIndex (2,4,5),false,(303877/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(67711/125000)⟩, ⟨areaIndex (2,3,5),false,(673823/1000000)⟩, ⟨areaIndex (1,2,3),false,(509197/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(43501/250000)⟩, ⟨areaIndex (1,2,3),true,(43501/250000)⟩, ⟨areaIndex (3,5,7),true,(36567/250000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[506, 514, 37, 16, 43, 4],⟨areaIndex (2,4,8),false,(445551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,5, false⟩,[507, 515, 38, 17, 10, 8, 6],⟨areaIndex (2,5,8),false,(467583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, true⟩,[508, 516, 39, 18, 40, 8],⟨areaIndex (4,5,8),false,(171277/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 5, 525, 27, 548, 52, 25],⟨areaIndex (0,1,7),true,(27101/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 6, 526, 28, 13, 533, 45],⟨areaIndex (1,5,7),true,(183751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[9, 519, 19, 32, 13, 44],⟨areaIndex (1,2,8),false,(235917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[10, 520, 20, 33, 16, 512],⟨areaIndex (1,3,8),false,(217969/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[11, 521, 21, 34, 11],⟨areaIndex (2,3,8),false,(82837/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[12, 522, 22, 35, 48, 20],⟨areaIndex (4,5,8),true,(3601/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[8, 32, 526, 531, 14, 6],⟨areaIndex (4,5,7),false,(16293/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,4, false⟩,[8, 13, 527, 35, 49, 51, 10],⟨areaIndex (1,4,7),false,(80979/200000)⟩⟩, .support 48 ⟨areaIndex (0,2,3), areaIndex (0,2,5), areaIndex (2,3,5), (110889/40000)⟩ [18, 44] ⟨areaIndex (0,2,3),false,(802593/1000000)⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(802593/1000000)⟩, ⟨areaIndex (1,4,7),false,(80979/200000)⟩, ⟨areaIndex (4,5,7),false,(16293/62500)⟩,
   ⟨areaIndex (4,5,8),true,(3601/25000)⟩, ⟨areaIndex (2,3,8),false,(82837/200000)⟩, ⟨areaIndex (1,3,8),false,(217969/500000)⟩,
   ⟨areaIndex (1,2,8),false,(235917/500000)⟩, ⟨areaIndex (1,5,7),true,(183751/1000000)⟩, ⟨areaIndex (0,1,7),true,(27101/200000)⟩,
   ⟨areaIndex (4,5,8),false,(171277/500000)⟩, ⟨areaIndex (2,5,8),false,(467583/1000000)⟩, ⟨areaIndex (2,4,8),false,(445551/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 45,[538, 35],⟨areaIndex (1,3,4),true,(719259/1000000)⟩⟩, .regular ⟨.polynomial 0,[530, 14],⟨areaIndex (2,3,4),true,(701457/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[18, 531],⟨areaIndex (3,7,8),false,(26593/125000)⟩⟩, .regular ⟨.polynomial 19,[11, 553, 543],⟨areaIndex (0,1,3),true,(64301/200000)⟩⟩,
   .regular ⟨.polynomial 60,[544, 11, 27],⟨areaIndex (1,3,5),true,(423019/1000000)⟩⟩, .regular ⟨.polynomial 59,[545, 543, 18],⟨areaIndex (1,3,8),true,(287607/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[42, 43, 29],⟨areaIndex (2,3,5),true,(232033/500000)⟩⟩, .regular ⟨.polynomial 21,[44, 536, 22],⟨areaIndex (2,5,8),true,(347959/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[534, 533, 11],⟨areaIndex (3,4,5),true,(8251/25000)⟩⟩, .regular ⟨.polynomial 56,[30, 35, 38, 61, 19],⟨areaIndex (1,2,4),true,(237239/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[41, 533, 43, 545, 14],⟨areaIndex (0,3,9),true,(34431/250000)⟩⟩, .regular ⟨.polynomial 25,[529, 30, 33, 2, 9],⟨areaIndex (1,3,5),false,(777239/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,3,5),false,(777239/1000000)⟩, ⟨areaIndex (0,3,9),true,(34431/250000)⟩, ⟨areaIndex (1,2,4),true,(237239/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(8251/25000)⟩, ⟨areaIndex (2,5,8),true,(347959/1000000)⟩, ⟨areaIndex (2,3,5),true,(232033/500000)⟩,
   ⟨areaIndex (1,3,8),true,(287607/1000000)⟩, ⟨areaIndex (1,3,5),true,(423019/1000000)⟩, ⟨areaIndex (0,1,3),true,(64301/200000)⟩,
   ⟨areaIndex (3,7,8),false,(26593/125000)⟩, ⟨areaIndex (2,3,4),true,(701457/1000000)⟩, ⟨areaIndex (1,3,4),true,(719259/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 26,[46, 3, 561, 11, 531],⟨areaIndex (1,4,5),true,(141243/1000000)⟩⟩, .regular ⟨.polynomial 27,[3, 4, 0, 11, 531],⟨areaIndex (2,4,5),true,(198329/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[532, 31, 1, 12, 5],⟨areaIndex (1,2,4),false,(130813/250000)⟩⟩, .regular ⟨.polynomial 27,[533, 32, 5, 6, 13],⟨areaIndex (1,4,5),false,(137907/500000)⟩⟩,
   .regular ⟨.polynomial 5,[6, 542, 15, 42, 32],⟨areaIndex (1,4,8),true,(297481/1000000)⟩⟩, .regular ⟨.polynomial 28,[3, 543, 43, 8, 33],⟨areaIndex (4,5,8),true,(73371/500000)⟩⟩,
   .regular ⟨.polynomial 53,[572, 4, 567, 39, 2],⟨areaIndex (0,2,5),true,(15693/125000)⟩⟩, .regular ⟨.polynomial 29,[0, 10, 568, 12, 36],⟨areaIndex (0,3,5),true,(139189/500000)⟩⟩,
   .regular ⟨.polynomial 30,[1, 2, 569, 12, 37],⟨areaIndex (0,5,8),true,(41779/250000)⟩⟩, .regular ⟨.polynomial 31,[561, 550, 559, 57, 18],⟨areaIndex (1,2,7),true,(64039/500000)⟩⟩,
   .regular ⟨.polynomial 57,[16, 551, 560, 61, 28],⟨areaIndex (3,7,8),true,(105771/1000000)⟩⟩, .regular ⟨.polynomial 32,[54, 10, 21, 577, 53, 44, 11],⟨areaIndex (0,2,4),true,(68157/250000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(68157/250000)⟩, ⟨areaIndex (3,7,8),true,(105771/1000000)⟩, ⟨areaIndex (1,2,7),true,(64039/500000)⟩,
   ⟨areaIndex (0,5,8),true,(41779/250000)⟩, ⟨areaIndex (0,3,5),true,(139189/500000)⟩, ⟨areaIndex (0,2,5),true,(15693/125000)⟩,
   ⟨areaIndex (4,5,8),true,(73371/500000)⟩, ⟨areaIndex (1,4,8),true,(297481/1000000)⟩, ⟨areaIndex (1,4,5),false,(137907/500000)⟩,
   ⟨areaIndex (1,2,4),false,(130813/250000)⟩, ⟨areaIndex (2,4,5),true,(198329/1000000)⟩, ⟨areaIndex (1,4,5),true,(141243/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 7,[22, 562, 550, 2, 50, 564, 25],⟨areaIndex (2,3,8),true,(65171/250000)⟩⟩, .regular ⟨.polynomial 7,[23, 563, 551, 3, 51, 565, 29],⟨areaIndex (1,4,7),true,(254837/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[22, 560, 56, 4, 60, 62, 544],⟨areaIndex (0,2,7),true,(140619/1000000)⟩⟩, .regular ⟨.polynomial 34,[18, 5, 14, 63, 22, 561, 545],⟨areaIndex (2,5,7),true,(122837/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[27, 557, 554, 6, 22, 562, 40],⟨areaIndex (2,3,7),true,(204597/1000000)⟩⟩, .regular ⟨.polynomial 35,[563, 554, 558, 20, 55, 52, 48],⟨areaIndex (4,7,8),true,(124683/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 555, 579, 5, 11, 556, 47],⟨areaIndex (0,3,8),true,(201639/1000000)⟩⟩, .regular ⟨.polynomial 9,[4, 581, 2],⟨areaIndex (0,2,3),true,(54777/125000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 570, 561],⟨areaIndex (1,2,8),true,(157039/500000)⟩⟩, .regular ⟨.polynomial 58,[573, 571, 10],⟨areaIndex (1,3,8),true,(291771/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[50, 5, 568],⟨areaIndex (3,4,7),false,(514997/1000000)⟩⟩, .regular ⟨.polynomial 41,[569, 564, 5],⟨areaIndex (2,4,8),true,(310683/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(310683/1000000)⟩, ⟨areaIndex (3,4,7),false,(514997/1000000)⟩, ⟨areaIndex (1,3,8),true,(291771/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(157039/500000)⟩, ⟨areaIndex (0,2,3),true,(54777/125000)⟩, ⟨areaIndex (0,3,8),true,(201639/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(124683/1000000)⟩, ⟨areaIndex (2,3,7),true,(204597/1000000)⟩, ⟨areaIndex (2,5,7),true,(122837/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(140619/1000000)⟩, ⟨areaIndex (1,4,7),true,(254837/1000000)⟩, ⟨areaIndex (2,3,8),true,(65171/250000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 42,[8, 565, 51],⟨areaIndex (2,5,8),true,(176493/500000)⟩⟩, .regular ⟨.polynomial 12,[563, 562, 19],⟨areaIndex (3,4,5),true,(166371/500000)⟩⟩,
   .support 63 ⟨areaIndex (3,4,5), areaIndex (3,4,7), areaIndex (4,5,7), (1023/1000)⟩ [40, 3] ⟨areaIndex (3,4,5),false,(262483/500000)⟩, .support 15 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [6, 44] ⟨areaIndex (1,2,3),true,(180237/1000000)⟩,
   .regular ⟨.polynomial 16,[0],⟨areaIndex (1,2,5),true,(180237/1000000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (2,3,5),false,(333629/500000)⟩⟩,
   .regular ⟨.polynomial 18,[40],⟨areaIndex (2,4,5),false,(298543/1000000)⟩⟩, .regular ⟨.polynomial 18,[29],⟨areaIndex (2,3,4),false,(801671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[44, 15, 594, 17, 23, 7, 569],⟨areaIndex (5,7,8),true,(142019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[51, 574, 583, 23, 44, 43, 571],⟨areaIndex (3,4,7),true,(168183/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,8, false⟩,[52, 575, 584, 24, 12, 21],⟨areaIndex (3,7,8),true,(10889/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,4, false⟩,[565, 573, 30, 13, 565],⟨areaIndex (1,4,8),false,(50957/100000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(50957/100000)⟩, ⟨areaIndex (3,7,8),true,(10889/100000)⟩, ⟨areaIndex (3,4,7),true,(168183/500000)⟩,
   ⟨areaIndex (5,7,8),true,(142019/1000000)⟩, ⟨areaIndex (2,3,4),false,(801671/1000000)⟩, ⟨areaIndex (2,4,5),false,(298543/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(333629/500000)⟩, ⟨areaIndex (1,2,5),true,(180237/1000000)⟩, ⟨areaIndex (1,2,3),true,(180237/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(262483/500000)⟩, ⟨areaIndex (3,4,5),true,(166371/500000)⟩, ⟨areaIndex (2,5,8),true,(176493/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[566, 574, 31, 14, 38, 4],⟨areaIndex (2,4,8),false,(4321/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,5, false⟩,[567, 575, 32, 15, 8, 7, 6],⟨areaIndex (2,5,8),false,(11471/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[568, 576, 33, 16, 593, 585, 235],⟨areaIndex (2,8,9),true,(160723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, true⟩,[569, 577, 34, 17, 35, 12],⟨areaIndex (4,5,8),false,(20487/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[57, 5, 590, 592, 606, 32, 31],⟨areaIndex (0,5,7),true,(74179/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[9, 579, 17, 28, 34, 33, 602],⟨areaIndex (0,5,8),true,(168617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[10, 580, 18, 29, 44, 53],⟨areaIndex (1,4,8),true,(153133/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[11, 581, 19, 30, 41, 17],⟨areaIndex (4,5,8),true,(151959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[7, 26, 585, 590, 54, 31],⟨areaIndex (2,3,7),true,(207079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[8, 27, 586, 591, 15, 19, 582],⟨areaIndex (3,5,7),false,(144201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[9, 28, 587, 592, 15, 6],⟨areaIndex (4,5,7),false,(248803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,4, false⟩,[9, 14, 588, 31, 44, 46, 11],⟨areaIndex (1,4,7),false,(192453/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(192453/500000)⟩, ⟨areaIndex (4,5,7),false,(248803/1000000)⟩, ⟨areaIndex (3,5,7),false,(144201/500000)⟩,
   ⟨areaIndex (2,3,7),true,(207079/1000000)⟩, ⟨areaIndex (4,5,8),true,(151959/1000000)⟩, ⟨areaIndex (1,4,8),true,(153133/500000)⟩,
   ⟨areaIndex (0,5,8),true,(168617/1000000)⟩, ⟨areaIndex (0,5,7),true,(74179/500000)⟩, ⟨areaIndex (4,5,8),false,(20487/62500)⟩,
   ⟨areaIndex (2,8,9),true,(160723/1000000)⟩, ⟨areaIndex (2,5,8),false,(11471/25000)⟩, ⟨areaIndex (2,4,8),false,(4321/10000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,4,8, true⟩,[10, 15, 589, 32, 24, 4],⟨areaIndex (4,7,8),true,(126961/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(126961/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(64301/200000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(54777/125000)⟩, ⟨areaIndex (0,3,5),true,(139189/500000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(201639/1000000)⟩, ⟨areaIndex (0,3,9),true,(34431/250000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(74179/500000)⟩, ⟨areaIndex (0,5,8),true,(168617/1000000)⟩, ⟨areaIndex (1,2,4),false,(130813/250000)⟩,
   ⟨areaIndex (1,2,7),true,(64039/500000)⟩, ⟨areaIndex (1,2,8),true,(157039/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(719259/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),false,(137907/500000)⟩,
   ⟨areaIndex (1,4,7),true,(254837/1000000)⟩, ⟨areaIndex (1,4,7),false,(192453/500000)⟩, ⟨areaIndex (1,4,8),true,(153133/500000)⟩,
   ⟨areaIndex (1,4,8),false,(50957/100000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(701457/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(207079/1000000)⟩, ⟨areaIndex (2,3,8),true,(65171/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),false,(298543/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(310683/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(11471/25000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(160723/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(166371/500000)⟩, ⟨areaIndex (3,4,7),true,(168183/500000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),false,(144201/500000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),false,(248803/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(151959/1000000)⟩, ⟨areaIndex (4,7,8),true,(126961/1000000)⟩]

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
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hsub : exported.all (state48.contains) = true := by decide +kernel
  intro e he
  exact hb49 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmppmmStage0
