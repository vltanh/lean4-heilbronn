module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmmmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(344603/500000)), ((105659/1000000),(299233/1000000)), ((93/250),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(299233/1000000)), ((86121/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((153741/500000),(907/1000)), ((119811/1000000),(667053/1000000)), ((121787/500000),(893993/1000000)), ((120971/1000000),(907/1000)), ((557493/1000000),(1)), ((119813/1000000),(119149/157000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (1,3,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (1,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩, ⟨areaIndex (1,4,5),false,(299233/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (0,2,3),false,(440635670699/500000000000)⟩,
   ⟨areaIndex (0,1,4),false,(299233/1000000)⟩, ⟨areaIndex (0,1,3),false,(377188576001/500000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(105659/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,4,5),true,(105659/1000000)⟩, ⟨areaIndex (1,3,4),true,(700767/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(122811423999/500000000000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(94218092377/500000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (869571287/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (299233/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990173713/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (440635670699/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (299233/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (377188576001/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (700767/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (122811423999/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (94218092377/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 3 2 4 7 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 4 7 0 2 3 5

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 7 0 2 3 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 4 7 2 3 5 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 8 0 2 3 4

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 8 2 3 4 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def terms15 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[(1,2,5),(1,4,5)]), ((-110889/40000),[(1,2,5)]), ((110889/40000),[(1,2,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 1) (b := 2)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((833/1000) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (833/1000))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms19 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .fan (0,2,3) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (3,4,7) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 1 5 0 2 3 4

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,3,4,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (2,3,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (3,4,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨2,0,3,7,8⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (0,3,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 33, 21],⟨areaIndex (0,3,7),false,(86909/125000)⟩⟩, .regular ⟨.polynomial 1,[2, 22, 18],⟨areaIndex (3,4,7),false,(170893/250000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 18, 14],⟨areaIndex (2,3,8),false,(170893/250000)⟩⟩, .regular ⟨.polynomial 3,[42, 34, 39, 38, 10],⟨areaIndex (0,2,5),true,(97021/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[42, 33, 40, 36, 10],⟨areaIndex (0,3,5),true,(163049/1000000)⟩⟩, .regular ⟨.polynomial 5,[28, 20, 26, 21, 2],⟨areaIndex (2,4,7),true,(107071/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 26, 36, 28, 11],⟨areaIndex (3,5,8),true,(15607/125000)⟩⟩, .regular ⟨.polynomial 7,[44, 21, 36, 32, 9],⟨areaIndex (0,3,4),true,(31329/125000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 38, 16, 43, 23, 0, 7],⟨areaIndex (2,4,8),true,(35169/250000)⟩⟩, .regular ⟨.polynomial 9,[44, 18, 4, 3, 5, 22, 9],⟨areaIndex (0,4,7),true,(112977/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[45, 18, 30, 0, 40, 4, 8],⟨areaIndex (0,2,8),true,(155097/1000000)⟩⟩, .regular ⟨.polynomial 11,[33, 19, 4, 5, 31, 20, 9],⟨areaIndex (2,5,8),true,(151933/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(151933/1000000)⟩, ⟨areaIndex (0,2,8),true,(155097/1000000)⟩, ⟨areaIndex (0,4,7),true,(112977/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(35169/250000)⟩, ⟨areaIndex (0,3,4),true,(31329/125000)⟩, ⟨areaIndex (3,5,8),true,(15607/125000)⟩,
   ⟨areaIndex (2,4,7),true,(107071/1000000)⟩, ⟨areaIndex (0,3,5),true,(163049/1000000)⟩, ⟨areaIndex (0,2,5),true,(97021/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(170893/250000)⟩, ⟨areaIndex (3,4,7),false,(170893/250000)⟩, ⟨areaIndex (0,3,7),false,(86909/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[47, 20, 4, 27, 46, 23, 13],⟨areaIndex (0,7,8),true,(6059/50000)⟩⟩, .regular ⟨.polynomial 13,[27, 28, 31, 24, 35, 21, 14],⟨areaIndex (5,7,8),true,(95469/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[15, 34, 5],⟨areaIndex (3,4,8),false,(56237/125000)⟩⟩, .regular ⟨.polynomial 15,[43],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 16,[30],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 17,[40],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[23, 38, 48, 7, 10, 41],⟨areaIndex (3,4,8),true,(19073/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, false⟩,[20, 0, 10, 39, 54, 53],⟨areaIndex (0,2,8),true,(43183/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[21, 1, 11, 40, 21],⟨areaIndex (2,3,8),false,(72039/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[0, 32, 36, 42, 56, 1],⟨areaIndex (0,2,7),true,(27973/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[1, 33, 37, 43, 44, 10],⟨areaIndex (2,5,7),true,(34127/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[2, 34, 38, 44, 24, 8],⟨areaIndex (3,4,7),false,(26461/40000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(26461/40000)⟩, ⟨areaIndex (2,5,7),true,(34127/250000)⟩, ⟨areaIndex (0,2,7),true,(27973/200000)⟩,
   ⟨areaIndex (2,3,8),false,(72039/125000)⟩, ⟨areaIndex (0,2,8),true,(43183/250000)⟩, ⟨areaIndex (3,4,8),true,(19073/125000)⟩,
   ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),false,(56237/125000)⟩, ⟨areaIndex (5,7,8),true,(95469/1000000)⟩, ⟨areaIndex (0,7,8),true,(6059/50000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[0, 32, 35, 5, 59, 58, 2],⟨areaIndex (0,2,8),true,(56149/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[1, 33, 36, 6, 47, 43, 2],⟨areaIndex (2,5,8),true,(39097/200000)⟩⟩,
   .support 18 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [10, 28] ⟨areaIndex (1,2,4),true,(62221/250000)⟩, .regular ⟨.polynomial 19,[14, 42],⟨areaIndex (0,2,3),true,(72103/100000)⟩⟩,
   .regular ⟨.polynomial 20,[43, 14],⟨areaIndex (2,3,5),true,(695319/1000000)⟩⟩, .regular ⟨.polynomial 0,[34, 7, 50],⟨areaIndex (0,3,7),false,(648407/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[35, 5, 60],⟨areaIndex (2,3,8),false,(140919/250000)⟩⟩, .regular ⟨.polynomial 22,[12, 42, 39],⟨areaIndex (3,4,7),true,(42323/125000)⟩⟩,
   .regular ⟨.polynomial 5,[55, 47, 53, 23, 1],⟨areaIndex (2,4,7),true,(137711/1000000)⟩⟩, .regular ⟨.polynomial 23,[67, 47, 62, 56, 15],⟨areaIndex (0,3,4),true,(268191/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 48, 58, 57, 38],⟨areaIndex (2,4,5),true,(107871/1000000)⟩⟩, .regular ⟨.polynomial 25,[71, 0, 64, 19, 37],⟨areaIndex (0,2,5),true,(120237/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(120237/1000000)⟩, ⟨areaIndex (2,4,5),true,(107871/1000000)⟩, ⟨areaIndex (0,3,4),true,(268191/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(137711/1000000)⟩, ⟨areaIndex (3,4,7),true,(42323/125000)⟩, ⟨areaIndex (2,3,8),false,(140919/250000)⟩,
   ⟨areaIndex (0,3,7),false,(648407/1000000)⟩, ⟨areaIndex (2,3,5),true,(695319/1000000)⟩, ⟨areaIndex (0,2,3),true,(72103/100000)⟩,
   ⟨areaIndex (1,2,4),true,(62221/250000)⟩, ⟨areaIndex (2,5,8),true,(39097/200000)⟩, ⟨areaIndex (0,2,8),true,(56149/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 26,[0, 50, 65, 7, 18],⟨areaIndex (0,3,5),true,(49573/200000)⟩⟩, .regular ⟨.polynomial 8,[4, 67, 45, 9, 52, 3, 7],⟨areaIndex (2,4,8),true,(80817/500000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 62, 61, 74, 4, 22, 41],⟨areaIndex (0,2,4),true,(217689/1000000)⟩⟩, .regular ⟨.polynomial 12,[11, 47, 5, 54, 0, 50, 40],⟨areaIndex (0,7,8),true,(64539/500000)⟩⟩,
   .regular ⟨.polynomial 13,[54, 55, 5, 51, 11, 48, 41],⟨areaIndex (5,7,8),true,(47923/500000)⟩⟩, .regular ⟨.polynomial 28,[42, 62, 8],⟨areaIndex (3,4,7),false,(638861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[47, 62, 72, 17, 8, 65],⟨areaIndex (3,4,8),true,(158143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[48, 63, 73, 18, 6, 14],⟨areaIndex (3,5,8),true,(151847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[45, 12, 11, 65, 49, 10],⟨areaIndex (0,3,7),false,(309387/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[46, 2, 7, 65, 46],⟨areaIndex (2,3,8),false,(109959/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[29, 2, 20, 66, 47, 11],⟨areaIndex (2,4,8),false,(211661/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[1, 58, 62, 68, 19, 22],⟨areaIndex (0,2,7),true,(39989/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(39989/250000)⟩, ⟨areaIndex (2,4,8),false,(211661/500000)⟩, ⟨areaIndex (2,3,8),false,(109959/200000)⟩,
   ⟨areaIndex (0,3,7),false,(309387/500000)⟩, ⟨areaIndex (3,5,8),true,(151847/1000000)⟩, ⟨areaIndex (3,4,8),true,(158143/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(638861/1000000)⟩, ⟨areaIndex (5,7,8),true,(47923/500000)⟩, ⟨areaIndex (0,7,8),true,(64539/500000)⟩,
   ⟨areaIndex (0,2,4),true,(217689/1000000)⟩, ⟨areaIndex (2,4,8),true,(80817/500000)⟩, ⟨areaIndex (0,3,5),true,(49573/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[2, 59, 63, 69, 19, 22],⟨areaIndex (2,5,7),true,(150683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[7, 57, 60, 6, 21, 10, 1],⟨areaIndex (0,2,8),true,(62509/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[8, 58, 61, 7, 21, 15, 1],⟨areaIndex (2,5,8),true,(12749/62500)⟩⟩, .regular ⟨.polynomial 19,[11, 66],⟨areaIndex (0,2,3),true,(22779/31250)⟩⟩,
   .regular ⟨.polynomial 20,[67, 11],⟨areaIndex (2,3,5),true,(43481/62500)⟩⟩, .regular ⟨.polynomial 21,[58, 3, 83],⟨areaIndex (2,3,8),false,(134559/250000)⟩⟩,
   .regular ⟨.polynomial 5,[77, 69, 75, 16, 0],⟨areaIndex (2,4,7),true,(73921/500000)⟩⟩, .regular ⟨.polynomial 23,[16, 69, 84, 78, 37],⟨areaIndex (0,3,4),true,(277081/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[92, 3, 19, 40, 59],⟨areaIndex (0,2,5),true,(67591/500000)⟩⟩, .regular ⟨.polynomial 26,[0, 71, 86, 4, 39],⟨areaIndex (0,3,5),true,(252521/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[78, 66, 73, 15, 11],⟨areaIndex (3,7,8),true,(24009/250000)⟩⟩, .regular ⟨.polynomial 8,[4, 89, 67, 7, 74, 3, 14],⟨areaIndex (2,4,8),true,(8671/50000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(8671/50000)⟩, ⟨areaIndex (3,7,8),true,(24009/250000)⟩, ⟨areaIndex (0,3,5),true,(252521/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(67591/500000)⟩, ⟨areaIndex (0,3,4),true,(277081/1000000)⟩, ⟨areaIndex (2,4,7),true,(73921/500000)⟩,
   ⟨areaIndex (2,3,8),false,(134559/250000)⟩, ⟨areaIndex (2,3,5),true,(43481/62500)⟩, ⟨areaIndex (0,2,3),true,(22779/31250)⟩,
   ⟨areaIndex (2,5,8),true,(12749/62500)⟩, ⟨areaIndex (0,2,8),true,(62509/250000)⟩, ⟨areaIndex (2,5,7),true,(150683/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 27,[8, 84, 83, 96, 4, 44, 63],⟨areaIndex (0,2,4),true,(221037/1000000)⟩⟩, .regular ⟨.polynomial 12,[9, 69, 5, 76, 0, 2, 62],⟨areaIndex (0,7,8),true,(132003/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[76, 77, 27, 3, 9, 70, 63],⟨areaIndex (5,7,8),true,(96263/1000000)⟩⟩, .regular ⟨.polynomial 28,[64, 84, 8],⟨areaIndex (3,4,7),false,(62873/100000)⟩⟩,
   .regular ⟨.polynomial 31,[85, 79, 5],⟨areaIndex (2,3,8),true,(70509/250000)⟩⟩, .regular ⟨.polynomial 32,[22, 6, 73],⟨areaIndex (3,4,7),true,(347179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[71, 1, 96, 16, 10, 89],⟨areaIndex (3,4,8),true,(20239/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[72, 2, 97, 17, 9, 14],⟨areaIndex (3,5,8),true,(154231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[69, 2, 13, 89, 73, 12],⟨areaIndex (0,3,7),false,(151889/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[70, 2, 9, 4, 70],⟨areaIndex (2,3,8),false,(3339/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[53, 2, 19, 5, 71, 35],⟨areaIndex (2,4,8),false,(83553/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[1, 12, 86, 92, 19, 21],⟨areaIndex (0,2,7),true,(170417/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(170417/1000000)⟩, ⟨areaIndex (2,4,8),false,(83553/200000)⟩, ⟨areaIndex (2,3,8),false,(3339/6250)⟩,
   ⟨areaIndex (0,3,7),false,(151889/250000)⟩, ⟨areaIndex (3,5,8),true,(154231/1000000)⟩, ⟨areaIndex (3,4,8),true,(20239/125000)⟩,
   ⟨areaIndex (3,4,7),true,(347179/1000000)⟩, ⟨areaIndex (2,3,8),true,(70509/250000)⟩, ⟨areaIndex (3,4,7),false,(62873/100000)⟩,
   ⟨areaIndex (5,7,8),true,(96263/1000000)⟩, ⟨areaIndex (0,7,8),true,(132003/1000000)⟩, ⟨areaIndex (0,2,4),true,(221037/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[2, 13, 87, 93, 19, 21],⟨areaIndex (2,5,7),true,(31323/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[9, 81, 14, 6, 21, 12, 1],⟨areaIndex (0,2,8),true,(130381/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[10, 82, 15, 7, 21, 39, 1],⟨areaIndex (2,5,8),true,(207373/1000000)⟩⟩, .regular ⟨.polynomial 19,[13, 90],⟨areaIndex (0,2,3),true,(731853/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[91, 13],⟨areaIndex (2,3,5),true,(696113/1000000)⟩⟩, .regular ⟨.polynomial 21,[82, 3, 107],⟨areaIndex (2,3,8),false,(52751/100000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 93, 4, 99, 0],⟨areaIndex (0,2,7),true,(87499/500000)⟩⟩, .regular ⟨.polynomial 5,[102, 94, 100, 19, 1],⟨areaIndex (2,4,7),true,(76463/500000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 95, 101, 5, 2],⟨areaIndex (2,5,7),true,(39821/250000)⟩⟩, .regular ⟨.polynomial 23,[20, 95, 110, 104, 63],⟨areaIndex (0,3,4),true,(278099/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[118, 5, 24, 66, 85],⟨areaIndex (0,2,5),true,(136533/1000000)⟩⟩, .regular ⟨.polynomial 26,[0, 97, 112, 6, 65],⟨areaIndex (0,3,5),true,(253059/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(253059/1000000)⟩, ⟨areaIndex (0,2,5),true,(136533/1000000)⟩, ⟨areaIndex (0,3,4),true,(278099/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(39821/250000)⟩, ⟨areaIndex (2,4,7),true,(76463/500000)⟩, ⟨areaIndex (0,2,7),true,(87499/500000)⟩,
   ⟨areaIndex (2,3,8),false,(52751/100000)⟩, ⟨areaIndex (2,3,5),true,(696113/1000000)⟩, ⟨areaIndex (0,2,3),true,(731853/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(207373/1000000)⟩, ⟨areaIndex (0,2,8),true,(130381/500000)⟩, ⟨areaIndex (2,5,7),true,(31323/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 30,[19, 92, 99, 17, 13],⟨areaIndex (3,7,8),true,(24707/250000)⟩⟩, .regular ⟨.polynomial 8,[5, 115, 93, 9, 100, 3, 16],⟨areaIndex (2,4,8),true,(44501/250000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 110, 109, 122, 4, 70, 89],⟨areaIndex (0,2,4),true,(55409/250000)⟩⟩, .regular ⟨.polynomial 12,[11, 95, 5, 102, 0, 2, 88],⟨areaIndex (0,7,8),true,(66601/500000)⟩⟩,
   .regular ⟨.polynomial 13,[102, 103, 53, 3, 11, 96, 89],⟨areaIndex (5,7,8),true,(48327/500000)⟩⟩, .regular ⟨.polynomial 28,[90, 110, 9],⟨areaIndex (3,4,7),false,(311823/500000)⟩⟩,
   .regular ⟨.polynomial 31,[111, 105, 5],⟨areaIndex (2,3,8),true,(71207/250000)⟩⟩, .regular ⟨.polynomial 32,[24, 6, 99],⟨areaIndex (3,4,7),true,(17687/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[97, 1, 122, 18, 10, 115],⟨areaIndex (3,4,8),true,(163119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[98, 2, 123, 19, 9, 16],⟨areaIndex (3,5,8),true,(155249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[95, 2, 14, 115, 99, 12],⟨areaIndex (0,3,7),false,(301147/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[78, 1, 20, 4, 96, 60],⟨areaIndex (2,4,8),false,(20689/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(20689/50000)⟩, ⟨areaIndex (0,3,7),false,(301147/500000)⟩, ⟨areaIndex (3,5,8),true,(155249/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(163119/1000000)⟩, ⟨areaIndex (3,4,7),true,(17687/50000)⟩, ⟨areaIndex (2,3,8),true,(71207/250000)⟩,
   ⟨areaIndex (3,4,7),false,(311823/500000)⟩, ⟨areaIndex (5,7,8),true,(48327/500000)⟩, ⟨areaIndex (0,7,8),true,(66601/500000)⟩,
   ⟨areaIndex (0,2,4),true,(55409/250000)⟩, ⟨areaIndex (2,4,8),true,(44501/250000)⟩, ⟨areaIndex (3,7,8),true,(24707/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[6, 104, 11, 3, 20, 9, 17],⟨areaIndex (0,2,8),true,(66357/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[7, 105, 12, 4, 20, 62, 16],⟨areaIndex (2,5,8),true,(104519/500000)⟩⟩,
   .regular ⟨.polynomial 19,[10, 113],⟨areaIndex (0,2,3),true,(183263/250000)⟩⟩, .regular ⟨.polynomial 20,[114, 10],⟨areaIndex (2,3,5),true,(87063/125000)⟩⟩,
   .regular ⟨.polynomial 21,[105, 3, 130],⟨areaIndex (2,3,8),false,(130711/250000)⟩⟩, .regular ⟨.polynomial 33,[2, 116, 4, 122, 0],⟨areaIndex (0,2,7),true,(88801/500000)⟩⟩,
   .regular ⟨.polynomial 5,[125, 117, 123, 16, 1],⟨areaIndex (2,4,7),true,(77553/500000)⟩⟩, .regular ⟨.polynomial 34,[3, 118, 124, 5, 2],⟨areaIndex (2,5,7),true,(161071/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[17, 118, 133, 127, 86],⟨areaIndex (0,3,4),true,(278281/1000000)⟩⟩, .regular ⟨.polynomial 29,[141, 5, 21, 89, 108],⟨areaIndex (0,2,5),true,(136721/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[0, 120, 135, 6, 88],⟨areaIndex (0,3,5),true,(50647/200000)⟩⟩, .regular ⟨.polynomial 30,[16, 115, 122, 14, 11],⟨areaIndex (3,7,8),true,(100679/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(100679/1000000)⟩, ⟨areaIndex (0,3,5),true,(50647/200000)⟩, ⟨areaIndex (0,2,5),true,(136721/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(278281/1000000)⟩, ⟨areaIndex (2,5,7),true,(161071/1000000)⟩, ⟨areaIndex (2,4,7),true,(77553/500000)⟩,
   ⟨areaIndex (0,2,7),true,(88801/500000)⟩, ⟨areaIndex (2,3,8),false,(130711/250000)⟩, ⟨areaIndex (2,3,5),true,(87063/125000)⟩,
   ⟨areaIndex (0,2,3),true,(183263/250000)⟩, ⟨areaIndex (2,5,8),true,(104519/500000)⟩, ⟨areaIndex (0,2,8),true,(66357/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 8,[5, 138, 116, 9, 123, 3, 13],⟨areaIndex (2,4,8),true,(180109/1000000)⟩⟩, .regular ⟨.polynomial 27,[10, 133, 132, 145, 4, 93, 112],⟨areaIndex (0,2,4),true,(44363/200000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 118, 5, 125, 0, 2, 111],⟨areaIndex (0,7,8),true,(133843/1000000)⟩⟩, .regular ⟨.polynomial 13,[125, 126, 76, 3, 11, 119, 112],⟨areaIndex (5,7,8),true,(48463/500000)⟩⟩,
   .regular ⟨.polynomial 28,[113, 133, 9],⟨areaIndex (3,4,7),false,(310733/500000)⟩⟩, .regular ⟨.polynomial 31,[134, 128, 5],⟨areaIndex (2,3,8),true,(286679/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[21, 6, 122],⟨areaIndex (3,4,7),true,(178399/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[120, 1, 145, 18, 10, 138],⟨areaIndex (3,4,8),true,(81881/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[121, 2, 146, 19, 9, 16],⟨areaIndex (3,5,8),true,(155879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[118, 2, 14, 138, 122, 12],⟨areaIndex (0,3,7),false,(300033/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[101, 1, 20, 4, 119, 83],⟨areaIndex (2,4,8),false,(411181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[6, 127, 11, 3, 20, 9, 17],⟨areaIndex (0,2,8),true,(53577/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(53577/200000)⟩, ⟨areaIndex (2,4,8),false,(411181/1000000)⟩, ⟨areaIndex (0,3,7),false,(300033/500000)⟩,
   ⟨areaIndex (3,5,8),true,(155879/1000000)⟩, ⟨areaIndex (3,4,8),true,(81881/500000)⟩, ⟨areaIndex (3,4,7),true,(178399/500000)⟩,
   ⟨areaIndex (2,3,8),true,(286679/1000000)⟩, ⟨areaIndex (3,4,7),false,(310733/500000)⟩, ⟨areaIndex (5,7,8),true,(48463/500000)⟩,
   ⟨areaIndex (0,7,8),true,(133843/1000000)⟩, ⟨areaIndex (0,2,4),true,(44363/200000)⟩, ⟨areaIndex (2,4,8),true,(180109/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[7, 128, 12, 4, 20, 85, 16],⟨areaIndex (2,5,8),true,(26247/125000)⟩⟩, .regular ⟨.polynomial 19,[10, 136],⟨areaIndex (0,2,3),true,(733693/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[137, 10],⟨areaIndex (2,3,5),true,(87097/125000)⟩⟩, .regular ⟨.polynomial 21,[128, 3, 153],⟨areaIndex (2,3,8),false,(520387/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 139, 4, 145, 0],⟨areaIndex (0,2,7),true,(35799/200000)⟩⟩, .regular ⟨.polynomial 5,[148, 140, 146, 16, 1],⟨areaIndex (2,4,7),true,(78107/500000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 141, 147, 5, 2],⟨areaIndex (2,5,7),true,(2532/15625)⟩⟩, .regular ⟨.polynomial 23,[17, 141, 156, 150, 109],⟨areaIndex (0,3,4),true,(55667/200000)⟩⟩,
   .regular ⟨.polynomial 29,[164, 5, 21, 112, 131],⟨areaIndex (0,2,5),true,(34199/250000)⟩⟩, .regular ⟨.polynomial 26,[0, 143, 158, 6, 111],⟨areaIndex (0,3,5),true,(12667/50000)⟩⟩,
   .regular ⟨.polynomial 30,[16, 138, 145, 14, 11],⟨areaIndex (3,7,8),true,(101879/1000000)⟩⟩, .regular ⟨.polynomial 8,[5, 161, 139, 9, 146, 3, 13],⟨areaIndex (2,4,8),true,(181057/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(181057/1000000)⟩, ⟨areaIndex (3,7,8),true,(101879/1000000)⟩, ⟨areaIndex (0,3,5),true,(12667/50000)⟩,
   ⟨areaIndex (0,2,5),true,(34199/250000)⟩, ⟨areaIndex (0,3,4),true,(55667/200000)⟩, ⟨areaIndex (2,5,7),true,(2532/15625)⟩,
   ⟨areaIndex (2,4,7),true,(78107/500000)⟩, ⟨areaIndex (0,2,7),true,(35799/200000)⟩, ⟨areaIndex (2,3,8),false,(520387/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(87097/125000)⟩, ⟨areaIndex (0,2,3),true,(733693/1000000)⟩, ⟨areaIndex (2,5,8),true,(26247/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 27,[10, 156, 155, 168, 4, 116, 135],⟨areaIndex (0,2,4),true,(221899/1000000)⟩⟩, .regular ⟨.polynomial 12,[11, 141, 5, 148, 0, 2, 134],⟨areaIndex (0,7,8),true,(134233/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[148, 149, 99, 3, 11, 142, 135],⟨areaIndex (5,7,8),true,(6069/62500)⟩⟩, .regular ⟨.polynomial 28,[136, 156, 9],⟨areaIndex (3,4,7),false,(310179/500000)⟩⟩,
   .regular ⟨.polynomial 31,[157, 151, 5],⟨areaIndex (2,3,8),true,(287879/1000000)⟩⟩, .regular ⟨.polynomial 32,[21, 6, 145],⟨areaIndex (3,4,7),true,(358641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[143, 1, 168, 18, 10, 161],⟨areaIndex (3,4,8),true,(164159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[144, 2, 169, 19, 9, 16],⟨areaIndex (3,5,8),true,(156287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[141, 2, 14, 161, 145, 12],⟨areaIndex (0,3,7),false,(598937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[124, 1, 20, 4, 142, 106],⟨areaIndex (2,4,8),false,(409497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[6, 150, 11, 3, 20, 9, 17],⟨areaIndex (0,2,8),true,(269197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[7, 151, 12, 4, 20, 108, 16],⟨areaIndex (2,5,8),true,(52623/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(52623/250000)⟩, ⟨areaIndex (0,2,8),true,(269197/1000000)⟩, ⟨areaIndex (2,4,8),false,(409497/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(598937/1000000)⟩, ⟨areaIndex (3,5,8),true,(156287/1000000)⟩, ⟨areaIndex (3,4,8),true,(164159/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(358641/1000000)⟩, ⟨areaIndex (2,3,8),true,(287879/1000000)⟩, ⟨areaIndex (3,4,7),false,(310179/500000)⟩,
   ⟨areaIndex (5,7,8),true,(6069/62500)⟩, ⟨areaIndex (0,7,8),true,(134233/1000000)⟩, ⟨areaIndex (0,2,4),true,(221899/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 19,[10, 159],⟨areaIndex (0,2,3),true,(734083/1000000)⟩⟩, .regular ⟨.polynomial 20,[160, 10],⟨areaIndex (2,3,5),true,(348477/500000)⟩⟩,
   .regular ⟨.polynomial 21,[151, 3, 176],⟨areaIndex (2,3,8),false,(20763/40000)⟩⟩, .regular ⟨.polynomial 33,[2, 162, 4, 168, 0],⟨areaIndex (0,2,7),true,(22469/125000)⟩⟩,
   .regular ⟨.polynomial 5,[171, 163, 169, 16, 1],⟨areaIndex (2,4,7),true,(156779/1000000)⟩⟩, .regular ⟨.polynomial 34,[3, 164, 170, 5, 2],⟨areaIndex (2,5,7),true,(81291/500000)⟩⟩,
   .regular ⟨.polynomial 23,[17, 164, 179, 173, 132],⟨areaIndex (0,3,4),true,(278361/1000000)⟩⟩, .regular ⟨.polynomial 29,[187, 5, 21, 135, 154],⟨areaIndex (0,2,5),true,(136843/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[0, 166, 181, 6, 134],⟨areaIndex (0,3,5),true,(7919/31250)⟩⟩, .regular ⟨.polynomial 30,[16, 161, 168, 14, 11],⟨areaIndex (3,7,8),true,(102661/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 184, 162, 9, 169, 3, 13],⟨areaIndex (2,4,8),true,(181551/1000000)⟩⟩, .regular ⟨.polynomial 27,[10, 179, 178, 191, 4, 139, 158],⟨areaIndex (0,2,4),true,(55487/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(55487/250000)⟩, ⟨areaIndex (2,4,8),true,(181551/1000000)⟩, ⟨areaIndex (3,7,8),true,(102661/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(7919/31250)⟩, ⟨areaIndex (0,2,5),true,(136843/1000000)⟩, ⟨areaIndex (0,3,4),true,(278361/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(81291/500000)⟩, ⟨areaIndex (2,4,7),true,(156779/1000000)⟩, ⟨areaIndex (0,2,7),true,(22469/125000)⟩,
   ⟨areaIndex (2,3,8),false,(20763/40000)⟩, ⟨areaIndex (2,3,5),true,(348477/500000)⟩, ⟨areaIndex (0,2,3),true,(734083/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 12,[11, 164, 5, 171, 0, 2, 157],⟨areaIndex (0,7,8),true,(134483/1000000)⟩⟩, .regular ⟨.polynomial 13,[171, 172, 122, 3, 11, 165, 158],⟨areaIndex (5,7,8),true,(4861/50000)⟩⟩,
   .regular ⟨.polynomial 28,[159, 179, 9],⟨areaIndex (3,4,7),false,(619793/1000000)⟩⟩, .regular ⟨.polynomial 31,[180, 174, 5],⟨areaIndex (2,3,8),true,(288661/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[21, 6, 168],⟨areaIndex (3,4,7),true,(17991/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[166, 1, 191, 18, 10, 184],⟨areaIndex (3,4,8),true,(82207/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[167, 2, 192, 19, 9, 16],⟨areaIndex (3,5,8),true,(156553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[164, 2, 14, 184, 168, 12],⟨areaIndex (0,3,7),false,(299181/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[147, 1, 20, 4, 165, 129],⟨areaIndex (2,4,8),false,(408399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[6, 173, 11, 3, 20, 9, 17],⟨areaIndex (0,2,8),true,(134959/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[7, 174, 12, 4, 20, 131, 16],⟨areaIndex (2,5,8),true,(26347/125000)⟩⟩, .regular ⟨.polynomial 19,[10, 182],⟨areaIndex (0,2,3),true,(734333/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(734333/1000000)⟩, ⟨areaIndex (2,5,8),true,(26347/125000)⟩, ⟨areaIndex (0,2,8),true,(134959/500000)⟩,
   ⟨areaIndex (2,4,8),false,(408399/1000000)⟩, ⟨areaIndex (0,3,7),false,(299181/500000)⟩, ⟨areaIndex (3,5,8),true,(156553/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(82207/500000)⟩, ⟨areaIndex (3,4,7),true,(17991/50000)⟩, ⟨areaIndex (2,3,8),true,(288661/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(619793/1000000)⟩, ⟨areaIndex (5,7,8),true,(4861/50000)⟩, ⟨areaIndex (0,7,8),true,(134483/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 20,[183, 10],⟨areaIndex (2,3,5),true,(69707/100000)⟩⟩, .regular ⟨.polynomial 21,[174, 3, 199],⟨areaIndex (2,3,8),false,(259177/500000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 185, 4, 191, 0],⟨areaIndex (0,2,7),true,(11261/62500)⟩⟩, .regular ⟨.polynomial 5,[194, 186, 192, 16, 1],⟨areaIndex (2,4,7),true,(78543/500000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 187, 193, 5, 2],⟨areaIndex (2,5,7),true,(509/3125)⟩⟩, .regular ⟨.polynomial 23,[17, 187, 202, 196, 155],⟨areaIndex (0,3,4),true,(34797/125000)⟩⟩,
   .regular ⟨.polynomial 29,[210, 5, 21, 158, 177],⟨areaIndex (0,2,5),true,(136873/1000000)⟩⟩, .regular ⟨.polynomial 26,[0, 189, 204, 6, 157],⟨areaIndex (0,3,5),true,(253453/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[16, 184, 191, 14, 11],⟨areaIndex (3,7,8),true,(103173/1000000)⟩⟩, .regular ⟨.polynomial 8,[5, 207, 185, 9, 192, 3, 13],⟨areaIndex (2,4,8),true,(90907/500000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 202, 201, 214, 4, 162, 181],⟨areaIndex (0,2,4),true,(221979/1000000)⟩⟩, .regular ⟨.polynomial 12,[11, 187, 5, 194, 0, 2, 180],⟨areaIndex (0,7,8),true,(26929/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(26929/200000)⟩, ⟨areaIndex (0,2,4),true,(221979/1000000)⟩, ⟨areaIndex (2,4,8),true,(90907/500000)⟩,
   ⟨areaIndex (3,7,8),true,(103173/1000000)⟩, ⟨areaIndex (0,3,5),true,(253453/1000000)⟩, ⟨areaIndex (0,2,5),true,(136873/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(34797/125000)⟩, ⟨areaIndex (2,5,7),true,(509/3125)⟩, ⟨areaIndex (2,4,7),true,(78543/500000)⟩,
   ⟨areaIndex (0,2,7),true,(11261/62500)⟩, ⟨areaIndex (2,3,8),false,(259177/500000)⟩, ⟨areaIndex (2,3,5),true,(69707/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 13,[194, 195, 145, 3, 11, 188, 181],⟨areaIndex (5,7,8),true,(6081/62500)⟩⟩, .regular ⟨.polynomial 28,[182, 202, 9],⟨areaIndex (3,4,7),false,(309743/500000)⟩⟩,
   .regular ⟨.polynomial 31,[203, 197, 5],⟨areaIndex (2,3,8),true,(289173/1000000)⟩⟩, .regular ⟨.polynomial 32,[21, 6, 191],⟨areaIndex (3,4,7),true,(360587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[189, 1, 214, 18, 10, 207],⟨areaIndex (3,4,8),true,(164581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[190, 2, 215, 19, 9, 16],⟨areaIndex (3,5,8),true,(156727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[187, 2, 14, 207, 191, 12],⟨areaIndex (0,3,7),false,(598049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[170, 1, 20, 4, 188, 152],⟨areaIndex (2,4,8),false,(407681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[6, 196, 11, 3, 20, 9, 17],⟨areaIndex (0,2,8),true,(27033/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[7, 197, 12, 4, 20, 154, 16],⟨areaIndex (2,5,8),true,(105469/500000)⟩⟩,
   .regular ⟨.polynomial 19,[10, 205],⟨areaIndex (0,2,3),true,(146899/200000)⟩⟩, .regular ⟨.polynomial 20,[206, 10],⟨areaIndex (2,3,5),true,(348573/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(348573/500000)⟩, ⟨areaIndex (0,2,3),true,(146899/200000)⟩, ⟨areaIndex (2,5,8),true,(105469/500000)⟩,
   ⟨areaIndex (0,2,8),true,(27033/100000)⟩, ⟨areaIndex (2,4,8),false,(407681/1000000)⟩, ⟨areaIndex (0,3,7),false,(598049/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(156727/1000000)⟩, ⟨areaIndex (3,4,8),true,(164581/1000000)⟩, ⟨areaIndex (3,4,7),true,(360587/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(289173/1000000)⟩, ⟨areaIndex (3,4,7),false,(309743/500000)⟩, ⟨areaIndex (5,7,8),true,(6081/62500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 21,[197, 3, 222],⟨areaIndex (2,3,8),false,(258971/500000)⟩⟩, .regular ⟨.polynomial 33,[2, 208, 4, 214, 0],⟨areaIndex (0,2,7),true,(180423/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[217, 209, 215, 16, 1],⟨areaIndex (2,4,7),true,(78629/500000)⟩⟩, .regular ⟨.polynomial 34,[3, 210, 216, 5, 2],⟨areaIndex (2,5,7),true,(40763/250000)⟩⟩,
   .regular ⟨.polynomial 23,[17, 210, 225, 219, 178],⟨areaIndex (0,3,4),true,(55677/200000)⟩⟩, .regular ⟨.polynomial 29,[233, 5, 21, 181, 200],⟨areaIndex (0,2,5),true,(136893/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[0, 212, 227, 6, 180],⟨areaIndex (0,3,5),true,(126741/500000)⟩⟩, .regular ⟨.polynomial 30,[16, 207, 214, 14, 11],⟨areaIndex (3,7,8),true,(10351/100000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 230, 208, 9, 215, 3, 13],⟨areaIndex (2,4,8),true,(181963/1000000)⟩⟩, .regular ⟨.polynomial 27,[10, 225, 224, 237, 4, 185, 204],⟨areaIndex (0,2,4),true,(110999/500000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 210, 5, 217, 0, 2, 203],⟨areaIndex (0,7,8),true,(4211/31250)⟩⟩, .regular ⟨.polynomial 13,[217, 218, 168, 3, 11, 211, 204],⟨areaIndex (5,7,8),true,(48673/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(48673/500000)⟩, ⟨areaIndex (0,7,8),true,(4211/31250)⟩, ⟨areaIndex (0,2,4),true,(110999/500000)⟩,
   ⟨areaIndex (2,4,8),true,(181963/1000000)⟩, ⟨areaIndex (3,7,8),true,(10351/100000)⟩, ⟨areaIndex (0,3,5),true,(126741/500000)⟩,
   ⟨areaIndex (0,2,5),true,(136893/1000000)⟩, ⟨areaIndex (0,3,4),true,(55677/200000)⟩, ⟨areaIndex (2,5,7),true,(40763/250000)⟩,
   ⟨areaIndex (2,4,7),true,(78629/500000)⟩, ⟨areaIndex (0,2,7),true,(180423/1000000)⟩, ⟨areaIndex (2,3,8),false,(258971/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 28,[205, 225, 9],⟨areaIndex (3,4,7),false,(309657/500000)⟩⟩, .regular ⟨.polynomial 31,[226, 220, 5],⟨areaIndex (2,3,8),true,(28951/100000)⟩⟩,
   .regular ⟨.polynomial 32,[21, 6, 214],⟨areaIndex (3,4,7),true,(361091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[212, 1, 237, 18, 10, 230],⟨areaIndex (3,4,8),true,(16469/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[213, 2, 238, 19, 9, 16],⟨areaIndex (3,5,8),true,(156841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[210, 2, 14, 230, 214, 12],⟨areaIndex (0,3,7),false,(298937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[193, 1, 20, 4, 211, 175],⟨areaIndex (2,4,8),false,(50901/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[6, 219, 11, 3, 20, 9, 17],⟨areaIndex (0,2,8),true,(135287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[7, 220, 12, 4, 20, 177, 16],⟨areaIndex (2,5,8),true,(105517/500000)⟩⟩, .regular ⟨.polynomial 19,[10, 228],⟨areaIndex (0,2,3),true,(367301/500000)⟩⟩,
   .regular ⟨.polynomial 20,[229, 10],⟨areaIndex (2,3,5),true,(174299/250000)⟩⟩, .regular ⟨.polynomial 21,[220, 3, 245],⟨areaIndex (2,3,8),false,(258849/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(258849/500000)⟩, ⟨areaIndex (2,3,5),true,(174299/250000)⟩, ⟨areaIndex (0,2,3),true,(367301/500000)⟩,
   ⟨areaIndex (2,5,8),true,(105517/500000)⟩, ⟨areaIndex (0,2,8),true,(135287/500000)⟩, ⟨areaIndex (2,4,8),false,(50901/125000)⟩,
   ⟨areaIndex (0,3,7),false,(298937/500000)⟩, ⟨areaIndex (3,5,8),true,(156841/1000000)⟩, ⟨areaIndex (3,4,8),true,(16469/100000)⟩,
   ⟨areaIndex (3,4,7),true,(361091/1000000)⟩, ⟨areaIndex (2,3,8),true,(28951/100000)⟩, ⟨areaIndex (3,4,7),false,(309657/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 33,[2, 231, 4, 237, 0],⟨areaIndex (0,2,7),true,(180571/1000000)⟩⟩, .regular ⟨.polynomial 5,[240, 232, 238, 16, 1],⟨areaIndex (2,4,7),true,(157359/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[16, 232, 247, 241, 200],⟨areaIndex (0,3,4),true,(278391/1000000)⟩⟩, .regular ⟨.polynomial 29,[255, 4, 20, 203, 222],⟨areaIndex (0,2,5),true,(27381/200000)⟩⟩,
   .regular ⟨.polynomial 26,[0, 234, 249, 5, 202],⟨areaIndex (0,3,5),true,(253501/1000000)⟩⟩, .regular ⟨.polynomial 30,[15, 229, 236, 13, 10],⟨areaIndex (3,7,8),true,(25933/250000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 252, 230, 8, 237, 3, 12],⟨areaIndex (2,4,8),true,(182049/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 247, 246, 259, 4, 207, 226],⟨areaIndex (0,2,4),true,(222011/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[10, 232, 5, 239, 0, 2, 225],⟨areaIndex (0,7,8),true,(67411/500000)⟩⟩, .regular ⟨.polynomial 35,[255, 0, 3],⟨areaIndex (0,3,7),true,(165777/500000)⟩⟩,
   .regular ⟨.polynomial 28,[227, 247, 8],⟨areaIndex (3,4,7),false,(619213/1000000)⟩⟩, .regular ⟨.polynomial 31,[248, 242, 5],⟨areaIndex (2,3,8),true,(72433/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(72433/250000)⟩, ⟨areaIndex (3,4,7),false,(619213/1000000)⟩, ⟨areaIndex (0,3,7),true,(165777/500000)⟩,
   ⟨areaIndex (0,7,8),true,(67411/500000)⟩, ⟨areaIndex (0,2,4),true,(222011/1000000)⟩, ⟨areaIndex (2,4,8),true,(182049/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(25933/250000)⟩, ⟨areaIndex (0,3,5),true,(253501/1000000)⟩, ⟨areaIndex (0,2,5),true,(27381/200000)⟩,
   ⟨areaIndex (0,3,4),true,(278391/1000000)⟩, ⟨areaIndex (2,4,7),true,(157359/1000000)⟩, ⟨areaIndex (0,2,7),true,(180571/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 32,[20, 6, 236],⟨areaIndex (3,4,7),true,(180711/500000)⟩⟩, .regular ⟨.polynomial 16,[14],⟨areaIndex (3,4,5),false,(75701/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[235, 2, 260, 18, 11, 253],⟨areaIndex (3,4,8),true,(82381/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[236, 3, 261, 19, 10, 16],⟨areaIndex (3,5,8),true,(156917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[233, 1, 9, 4, 205, 257],⟨areaIndex (1,4,8),true,(96933/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,4, true⟩,[234, 2, 10, 5, 234],⟨areaIndex (3,4,8),false,(397791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[235, 3, 11, 6, 217, 248],⟨areaIndex (3,5,8),false,(191963/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[218, 3, 22, 7, 263, 219],⟨areaIndex (1,2,8),true,(154039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[20, 14, 251, 257, 209, 261, 3],⟨areaIndex (1,4,7),true,(5919/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[21, 15, 252, 258, 260, 14],⟨areaIndex (2,4,7),true,(78687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[11, 246, 16, 7, 24, 14, 21],⟨areaIndex (0,2,8),true,(270723/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(270723/1000000)⟩, ⟨areaIndex (2,4,7),true,(78687/500000)⟩, ⟨areaIndex (1,4,7),true,(5919/20000)⟩,
   ⟨areaIndex (1,2,8),true,(154039/1000000)⟩, ⟨areaIndex (3,5,8),false,(191963/500000)⟩, ⟨areaIndex (3,4,8),false,(397791/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(96933/500000)⟩, ⟨areaIndex (3,5,8),true,(156917/1000000)⟩, ⟨areaIndex (3,4,8),true,(82381/500000)⟩,
   ⟨areaIndex (3,4,5),false,(75701/250000)⟩, ⟨areaIndex (3,4,7),true,(180711/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(367301/500000)⟩,
   ⟨areaIndex (0,2,8),true,(270723/1000000)⟩, ⟨areaIndex (0,3,7),true,(165777/500000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(154039/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(5919/20000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(72433/250000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(78687/500000)⟩, ⟨areaIndex (2,4,8),true,(182049/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(75701/250000)⟩, ⟨areaIndex (3,4,7),true,(180711/500000)⟩,
   ⟨areaIndex (3,4,8),true,(82381/500000)⟩, ⟨areaIndex (3,4,8),false,(397791/1000000)⟩, ⟨areaIndex (3,5,8),false,(191963/500000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state19.contains) = true := by decide +kernel
  intro e he
  exact hb20 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmmmppStage0
