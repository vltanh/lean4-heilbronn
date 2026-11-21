module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmppStage0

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩, ⟨areaIndex (1,4,5),false,(299233/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (1,2,4),false,(48513/62500)⟩,
   ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(440635670699/500000000000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(105659/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,4,5),true,(105659/1000000)⟩, ⟨areaIndex (1,3,4),true,(700767/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(94218092377/500000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(37775002747/250000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (48513/62500) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (440635670699/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (94218092377/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (37775002747/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,1,2,3,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 4 7 2 3 5 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 7 8 2 3 4 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,3,4,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,3,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (3,4,7,8)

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

def terms17 : SignedPoly := [((1),[(1,2,5),(1,4,5)]), ((-110889/40000),[(1,2,5)]), ((110889/40000),[(1,2,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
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
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms18 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation19 : Relation := .fan (0,3,5) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (2,3,5) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (2,3,8) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 3 5 2 4 7 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (3,4,7) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨2,1,3,5,8⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 25, 21],⟨areaIndex (3,4,7),false,(170893/250000)⟩⟩, .regular ⟨.polynomial 1,[2, 21, 16],⟨areaIndex (2,3,8),false,(170893/250000)⟩⟩,
   .regular ⟨.polynomial 2,[43, 29, 40, 32, 10],⟨areaIndex (1,2,4),true,(66447/500000)⟩⟩, .regular ⟨.polynomial 3,[44, 29, 40, 33, 11],⟨areaIndex (1,2,5),true,(2567/25000)⟩⟩,
   .regular ⟨.polynomial 4,[31, 23, 29, 24, 2],⟨areaIndex (2,4,7),true,(107071/1000000)⟩⟩, .regular ⟨.polynomial 5,[32, 19, 29, 22, 5],⟨areaIndex (3,4,8),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 22, 35, 1, 7],⟨areaIndex (1,4,7),true,(32231/250000)⟩⟩, .regular ⟨.polynomial 7,[36, 16, 0, 1, 6],⟨areaIndex (1,4,8),true,(113017/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[35, 17, 3, 2, 7],⟨areaIndex (2,4,8),true,(1091/10000)⟩⟩, .regular ⟨.polynomial 9,[48, 35, 44, 5, 12],⟨areaIndex (0,2,5),true,(47057/500000)⟩⟩,
   .regular ⟨.polynomial 10,[36, 19, 24, 5, 34, 20, 9],⟨areaIndex (2,5,8),true,(146943/1000000)⟩⟩, .regular ⟨.polynomial 11,[28, 30, 33, 24, 37, 20, 12],⟨areaIndex (5,7,8),true,(95469/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(95469/1000000)⟩, ⟨areaIndex (2,5,8),true,(146943/1000000)⟩, ⟨areaIndex (0,2,5),true,(47057/500000)⟩,
   ⟨areaIndex (2,4,8),true,(1091/10000)⟩, ⟨areaIndex (1,4,8),true,(113017/1000000)⟩, ⟨areaIndex (1,4,7),true,(32231/250000)⟩,
   ⟨areaIndex (3,4,8),true,(93731/1000000)⟩, ⟨areaIndex (2,4,7),true,(107071/1000000)⟩, ⟨areaIndex (1,2,5),true,(2567/25000)⟩,
   ⟨areaIndex (1,2,4),true,(66447/500000)⟩, ⟨areaIndex (2,3,8),false,(170893/250000)⟩, ⟨areaIndex (3,4,7),false,(170893/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[13, 37, 7],⟨areaIndex (3,4,7),false,(669501/1000000)⟩⟩, .regular ⟨.polynomial 13,[14, 4, 7],⟨areaIndex (2,3,8),false,(666741/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 27, 23],⟨areaIndex (3,4,7),true,(279731/1000000)⟩⟩, .regular ⟨.polynomial 15,[45],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 16,[33],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[24, 35, 48, 53, 51, 41, 28],⟨areaIndex (3,7,8),true,(4717/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[24, 12, 50, 52, 58, 47],⟨areaIndex (1,3,8),true,(18691/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[23, 13, 11, 0, 58, 54, 52],⟨areaIndex (0,5,8),true,(14563/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[21, 5, 15, 45, 3, 37],⟨areaIndex (3,5,7),false,(172093/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[4, 35, 10, 45, 48, 38],⟨areaIndex (3,4,8),true,(99767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[8, 4, 41, 47, 12, 57, 2],⟨areaIndex (0,5,7),true,(4921/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[9, 5, 42, 48, 20, 52, 15],⟨areaIndex (1,4,7),true,(99257/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(99257/500000)⟩, ⟨areaIndex (0,5,7),true,(4921/40000)⟩, ⟨areaIndex (3,4,8),true,(99767/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(172093/250000)⟩, ⟨areaIndex (0,5,8),true,(14563/125000)⟩, ⟨areaIndex (1,3,8),true,(18691/200000)⟩,
   ⟨areaIndex (3,7,8),true,(4717/40000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279731/1000000)⟩, ⟨areaIndex (2,3,8),false,(666741/1000000)⟩, ⟨areaIndex (3,4,7),false,(669501/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[10, 6, 43, 49, 51, 15],⟨areaIndex (2,4,7),true,(112019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[11, 7, 44, 50, 51, 14],⟨areaIndex (2,5,7),true,(58649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[13, 35, 8, 4, 61, 59, 3],⟨areaIndex (0,5,8),true,(123311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[14, 36, 9, 5, 54, 2],⟨areaIndex (2,4,8),true,(22619/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[15, 37, 10, 6, 54, 50, 2],⟨areaIndex (2,5,8),true,(189119/1000000)⟩⟩, .support 17 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [13, 31] ⟨areaIndex (1,2,4),true,(62221/250000)⟩,
   .regular ⟨.polynomial 18,[49, 18],⟨areaIndex (2,3,5),true,(695319/1000000)⟩⟩, .regular ⟨.polynomial 19,[65, 4, 45],⟨areaIndex (0,3,5),true,(309311/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[33, 57, 7],⟨areaIndex (3,4,7),false,(664553/1000000)⟩⟩, .regular ⟨.polynomial 20,[16, 4, 47],⟨areaIndex (2,3,8),false,(624881/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[59, 53, 16],⟨areaIndex (2,3,8),true,(12157/40000)⟩⟩, .regular ⟨.polynomial 4,[62, 54, 60, 7, 1],⟨areaIndex (2,4,7),true,(60059/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(60059/500000)⟩, ⟨areaIndex (2,3,8),true,(12157/40000)⟩, ⟨areaIndex (2,3,8),false,(624881/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(664553/1000000)⟩, ⟨areaIndex (0,3,5),true,(309311/1000000)⟩, ⟨areaIndex (2,3,5),true,(695319/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(62221/250000)⟩, ⟨areaIndex (2,5,8),true,(189119/1000000)⟩, ⟨areaIndex (2,4,8),true,(22619/200000)⟩,
   ⟨areaIndex (0,5,8),true,(123311/1000000)⟩, ⟨areaIndex (2,5,7),true,(58649/500000)⟩, ⟨areaIndex (2,4,7),true,(112019/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 22,[5, 55, 61, 7, 2],⟨areaIndex (2,5,7),true,(131629/1000000)⟩⟩, .regular ⟨.polynomial 5,[64, 51, 2, 54, 20],⟨areaIndex (3,4,8),true,(102323/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 55, 66, 65, 42],⟨areaIndex (2,4,5),true,(107871/1000000)⟩⟩, .regular ⟨.polynomial 7,[68, 48, 15, 1, 6],⟨areaIndex (1,4,8),true,(128633/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[79, 9, 8, 24, 43],⟨areaIndex (0,2,5),true,(7623/50000)⟩⟩, .regular ⟨.polynomial 24,[5, 55, 50, 10, 60, 58, 20],⟨areaIndex (2,4,8),true,(122731/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[59, 61, 3, 24, 11, 51, 43],⟨areaIndex (5,7,8),true,(49469/500000)⟩⟩, .regular ⟨.polynomial 12,[44, 68, 7],⟨areaIndex (3,4,7),false,(328227/500000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 26, 53],⟨areaIndex (3,4,7),true,(9789/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[52, 63, 76, 81, 79, 10, 56],⟨areaIndex (3,7,8),true,(24253/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[47, 1, 10, 71, 29, 63],⟨areaIndex (3,5,7),false,(674763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[48, 9, 5, 12, 6, 15, 80],⟨areaIndex (0,5,8),true,(65263/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(65263/500000)⟩, ⟨areaIndex (3,5,7),false,(674763/1000000)⟩, ⟨areaIndex (3,7,8),true,(24253/200000)⟩,
   ⟨areaIndex (3,4,7),true,(9789/31250)⟩, ⟨areaIndex (3,4,7),false,(328227/500000)⟩, ⟨areaIndex (5,7,8),true,(49469/500000)⟩,
   ⟨areaIndex (2,4,8),true,(122731/1000000)⟩, ⟨areaIndex (0,2,5),true,(7623/50000)⟩, ⟨areaIndex (1,4,8),true,(128633/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(107871/1000000)⟩, ⟨areaIndex (3,4,8),true,(102323/1000000)⟩, ⟨areaIndex (2,5,7),true,(131629/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[14, 2, 67, 73, 7, 16, 0],⟨areaIndex (0,5,7),true,(16139/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[15, 3, 68, 74, 19, 78, 9],⟨areaIndex (1,4,7),true,(118559/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[16, 4, 69, 75, 77, 8],⟨areaIndex (2,4,7),true,(7597/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[7, 60, 5, 13, 19, 84, 2],⟨areaIndex (0,5,8),true,(4197/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[8, 61, 6, 14, 21, 13, 15],⟨areaIndex (2,5,8),true,(97399/500000)⟩⟩, .regular ⟨.polynomial 18,[72, 10],⟨areaIndex (2,3,5),true,(174697/250000)⟩⟩,
   .regular ⟨.polynomial 19,[88, 2, 68],⟨areaIndex (0,3,5),true,(20019/62500)⟩⟩, .regular ⟨.polynomial 0,[56, 80, 4],⟨areaIndex (3,4,7),false,(32751/50000)⟩⟩,
   .regular ⟨.polynomial 20,[39, 3, 70],⟨areaIndex (2,3,8),false,(309601/500000)⟩⟩, .regular ⟨.polynomial 21,[82, 76, 11],⟨areaIndex (2,3,8),true,(61453/200000)⟩⟩,
   .regular ⟨.polynomial 4,[85, 77, 83, 16, 1],⟨areaIndex (2,4,7),true,(122667/1000000)⟩⟩, .regular ⟨.polynomial 22,[5, 78, 84, 6, 2],⟨areaIndex (2,5,7),true,(13421/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(13421/100000)⟩, ⟨areaIndex (2,4,7),true,(122667/1000000)⟩, ⟨areaIndex (2,3,8),true,(61453/200000)⟩,
   ⟨areaIndex (2,3,8),false,(309601/500000)⟩, ⟨areaIndex (3,4,7),false,(32751/50000)⟩, ⟨areaIndex (0,3,5),true,(20019/62500)⟩,
   ⟨areaIndex (2,3,5),true,(174697/250000)⟩, ⟨areaIndex (2,5,8),true,(97399/500000)⟩, ⟨areaIndex (0,5,8),true,(4197/31250)⟩,
   ⟨areaIndex (2,4,7),true,(7597/62500)⟩, ⟨areaIndex (1,4,7),true,(118559/500000)⟩, ⟨areaIndex (0,5,7),true,(16139/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 5,[87, 74, 2, 77, 43],⟨areaIndex (3,4,8),true,(20533/200000)⟩⟩, .regular ⟨.polynomial 7,[90, 70, 11, 0, 5],⟨areaIndex (1,4,8),true,(6833/50000)⟩⟩,
   .regular ⟨.polynomial 9,[101, 8, 7, 46, 65],⟨areaIndex (0,2,5),true,(155883/1000000)⟩⟩, .regular ⟨.polynomial 24,[4, 77, 72, 9, 82, 80, 16],⟨areaIndex (2,4,8),true,(25207/200000)⟩⟩,
   .regular ⟨.polynomial 11,[81, 83, 25, 18, 10, 73, 65],⟨areaIndex (5,7,8),true,(24931/250000)⟩⟩, .regular ⟨.polynomial 12,[66, 90, 6],⟨areaIndex (3,4,7),false,(130781/200000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 20, 75],⟨areaIndex (3,4,7),true,(31693/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[74, 85, 98, 103, 101, 9, 78],⟨areaIndex (3,7,8),true,(7607/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[69, 1, 9, 93, 51, 85],⟨areaIndex (3,5,7),false,(84013/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[12, 1, 88, 94, 6, 14, 17],⟨areaIndex (0,5,7),true,(166481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[13, 2, 89, 95, 40, 99, 8],⟨areaIndex (1,4,7),true,(60861/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[14, 3, 90, 96, 98, 7],⟨areaIndex (2,4,7),true,(123163/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(123163/1000000)⟩, ⟨areaIndex (1,4,7),true,(60861/250000)⟩, ⟨areaIndex (0,5,7),true,(166481/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(84013/125000)⟩, ⟨areaIndex (3,7,8),true,(7607/62500)⟩, ⟨areaIndex (3,4,7),true,(31693/100000)⟩,
   ⟨areaIndex (3,4,7),false,(130781/200000)⟩, ⟨areaIndex (5,7,8),true,(24931/250000)⟩, ⟨areaIndex (2,4,8),true,(25207/200000)⟩,
   ⟨areaIndex (0,2,5),true,(155883/1000000)⟩, ⟨areaIndex (1,4,8),true,(6833/50000)⟩, ⟨areaIndex (3,4,8),true,(20533/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[6, 81, 4, 11, 17, 105, 2],⟨areaIndex (0,5,8),true,(4277/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[7, 82, 5, 12, 19, 34, 13],⟨areaIndex (2,5,8),true,(196047/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[93, 9],⟨areaIndex (2,3,5),true,(349787/500000)⟩⟩, .regular ⟨.polynomial 19,[109, 2, 89],⟨areaIndex (0,3,5),true,(20179/62500)⟩⟩,
   .regular ⟨.polynomial 0,[77, 101, 4],⟨areaIndex (3,4,7),false,(653409/1000000)⟩⟩, .regular ⟨.polynomial 20,[60, 3, 91],⟨areaIndex (2,3,8),false,(617953/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[103, 97, 10],⟨areaIndex (2,3,8),true,(4808/15625)⟩⟩, .regular ⟨.polynomial 4,[106, 98, 104, 15, 1],⟨areaIndex (2,4,7),true,(30853/250000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 99, 105, 6, 2],⟨areaIndex (2,5,7),true,(33697/250000)⟩⟩, .regular ⟨.polynomial 5,[108, 95, 2, 98, 64],⟨areaIndex (3,4,8),true,(102711/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[111, 91, 11, 0, 5],⟨areaIndex (1,4,8),true,(17251/125000)⟩⟩, .regular ⟨.polynomial 9,[122, 8, 7, 67, 86],⟨areaIndex (0,2,5),true,(156679/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(156679/1000000)⟩, ⟨areaIndex (1,4,8),true,(17251/125000)⟩, ⟨areaIndex (3,4,8),true,(102711/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(33697/250000)⟩, ⟨areaIndex (2,4,7),true,(30853/250000)⟩, ⟨areaIndex (2,3,8),true,(4808/15625)⟩,
   ⟨areaIndex (2,3,8),false,(617953/1000000)⟩, ⟨areaIndex (3,4,7),false,(653409/1000000)⟩, ⟨areaIndex (0,3,5),true,(20179/62500)⟩,
   ⟨areaIndex (2,3,5),true,(349787/500000)⟩, ⟨areaIndex (2,5,8),true,(196047/1000000)⟩, ⟨areaIndex (0,5,8),true,(4277/31250)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 24,[4, 98, 93, 9, 103, 101, 15],⟨areaIndex (2,4,8),true,(63373/500000)⟩⟩, .regular ⟨.polynomial 11,[102, 104, 46, 17, 10, 94, 86],⟨areaIndex (5,7,8),true,(99863/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[87, 111, 6],⟨areaIndex (3,4,7),false,(16329/25000)⟩⟩, .regular ⟨.polynomial 14,[5, 19, 96],⟨areaIndex (3,4,7),true,(317423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[95, 106, 119, 124, 122, 9, 99],⟨areaIndex (3,7,8),true,(30443/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[90, 1, 9, 114, 72, 106],⟨areaIndex (3,5,7),false,(671327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[12, 1, 109, 115, 6, 14, 17],⟨areaIndex (0,5,7),true,(168761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[13, 2, 110, 116, 61, 120, 8],⟨areaIndex (1,4,7),true,(4891/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[14, 3, 111, 117, 119, 7],⟨areaIndex (2,4,7),true,(123519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[6, 102, 4, 11, 17, 126, 2],⟨areaIndex (0,5,8),true,(68821/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[7, 103, 5, 12, 19, 55, 13],⟨areaIndex (2,5,8),true,(196353/1000000)⟩⟩, .regular ⟨.polynomial 18,[114, 9],⟨areaIndex (2,3,5),true,(699713/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(699713/1000000)⟩, ⟨areaIndex (2,5,8),true,(196353/1000000)⟩, ⟨areaIndex (0,5,8),true,(68821/500000)⟩,
   ⟨areaIndex (2,4,7),true,(123519/1000000)⟩, ⟨areaIndex (1,4,7),true,(4891/20000)⟩, ⟨areaIndex (0,5,7),true,(168761/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(671327/1000000)⟩, ⟨areaIndex (3,7,8),true,(30443/250000)⟩, ⟨areaIndex (3,4,7),true,(317423/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(16329/25000)⟩, ⟨areaIndex (5,7,8),true,(99863/1000000)⟩, ⟨areaIndex (2,4,8),true,(63373/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 19,[130, 2, 110],⟨areaIndex (0,3,5),true,(161821/500000)⟩⟩, .regular ⟨.polynomial 0,[98, 122, 4],⟨areaIndex (3,4,7),false,(653053/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[81, 3, 112],⟨areaIndex (2,3,8),false,(617647/1000000)⟩⟩, .regular ⟨.polynomial 21,[124, 118, 10],⟨areaIndex (2,3,8),true,(76943/250000)⟩⟩,
   .regular ⟨.polynomial 4,[127, 119, 125, 15, 1],⟨areaIndex (2,4,7),true,(6179/50000)⟩⟩, .regular ⟨.polynomial 22,[5, 120, 126, 6, 2],⟨areaIndex (2,5,7),true,(134921/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[129, 116, 2, 119, 85],⟨areaIndex (3,4,8),true,(102717/1000000)⟩⟩, .regular ⟨.polynomial 7,[132, 112, 11, 0, 5],⟨areaIndex (1,4,8),true,(138259/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[143, 8, 7, 88, 107],⟨areaIndex (0,2,5),true,(156911/1000000)⟩⟩, .regular ⟨.polynomial 24,[4, 119, 114, 9, 124, 122, 15],⟨areaIndex (2,4,8),true,(25387/200000)⟩⟩,
   .regular ⟨.polynomial 11,[123, 125, 67, 17, 10, 115, 107],⟨areaIndex (5,7,8),true,(19977/200000)⟩⟩, .regular ⟨.polynomial 12,[108, 132, 6],⟨areaIndex (3,4,7),false,(10203/15625)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(10203/15625)⟩, ⟨areaIndex (5,7,8),true,(19977/200000)⟩, ⟨areaIndex (2,4,8),true,(25387/200000)⟩,
   ⟨areaIndex (0,2,5),true,(156911/1000000)⟩, ⟨areaIndex (1,4,8),true,(138259/1000000)⟩, ⟨areaIndex (3,4,8),true,(102717/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(134921/1000000)⟩, ⟨areaIndex (2,4,7),true,(6179/50000)⟩, ⟨areaIndex (2,3,8),true,(76943/250000)⟩,
   ⟨areaIndex (2,3,8),false,(617647/1000000)⟩, ⟨areaIndex (3,4,7),false,(653053/1000000)⟩, ⟨areaIndex (0,3,5),true,(161821/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 14,[5, 19, 117],⟨areaIndex (3,4,7),true,(317489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[116, 127, 140, 145, 143, 9, 120],⟨areaIndex (3,7,8),true,(6089/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[111, 1, 9, 135, 93, 127],⟨areaIndex (3,5,7),false,(41947/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[12, 1, 130, 136, 6, 14, 17],⟨areaIndex (0,5,7),true,(169447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[13, 2, 131, 137, 82, 141, 8],⟨areaIndex (1,4,7),true,(7649/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[14, 3, 132, 138, 140, 7],⟨areaIndex (2,4,7),true,(123609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[6, 123, 4, 11, 17, 147, 2],⟨areaIndex (0,5,8),true,(137873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[7, 124, 5, 12, 19, 76, 13],⟨areaIndex (2,5,8),true,(3069/15625)⟩⟩,
   .regular ⟨.polynomial 18,[135, 9],⟨areaIndex (2,3,5),true,(139947/200000)⟩⟩, .regular ⟨.polynomial 19,[151, 2, 131],⟨areaIndex (0,3,5),true,(323873/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[119, 143, 4],⟨areaIndex (3,4,7),false,(652963/1000000)⟩⟩, .regular ⟨.polynomial 20,[102, 3, 133],⟨areaIndex (2,3,8),false,(38599/62500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(38599/62500)⟩, ⟨areaIndex (3,4,7),false,(652963/1000000)⟩, ⟨areaIndex (0,3,5),true,(323873/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(139947/200000)⟩, ⟨areaIndex (2,5,8),true,(3069/15625)⟩, ⟨areaIndex (0,5,8),true,(137873/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(123609/1000000)⟩, ⟨areaIndex (1,4,7),true,(7649/31250)⟩, ⟨areaIndex (0,5,7),true,(169447/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(41947/62500)⟩, ⟨areaIndex (3,7,8),true,(6089/50000)⟩, ⟨areaIndex (3,4,7),true,(317489/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 21,[145, 139, 10],⟨areaIndex (2,3,8),true,(15389/50000)⟩⟩, .regular ⟨.polynomial 4,[148, 140, 146, 15, 1],⟨areaIndex (2,4,7),true,(123621/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 141, 147, 6, 2],⟨areaIndex (2,5,7),true,(33737/250000)⟩⟩, .regular ⟨.polynomial 5,[150, 137, 2, 140, 106],⟨areaIndex (3,4,8),true,(51359/500000)⟩⟩,
   .regular ⟨.polynomial 7,[153, 133, 11, 0, 5],⟨areaIndex (1,4,8),true,(138313/1000000)⟩⟩, .regular ⟨.polynomial 9,[164, 8, 7, 109, 128],⟨areaIndex (0,2,5),true,(78489/500000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 140, 135, 9, 145, 143, 15],⟨areaIndex (2,4,8),true,(126977/1000000)⟩⟩, .regular ⟨.polynomial 11,[144, 146, 88, 17, 10, 136, 128],⟨areaIndex (5,7,8),true,(99889/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[129, 153, 6],⟨areaIndex (3,4,7),false,(652951/1000000)⟩⟩, .regular ⟨.polynomial 14,[5, 19, 138],⟨areaIndex (3,4,7),true,(158749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[137, 148, 161, 166, 164, 9, 141],⟨areaIndex (3,7,8),true,(121781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[132, 1, 9, 156, 114, 148],⟨areaIndex (3,5,7),false,(671109/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(671109/1000000)⟩, ⟨areaIndex (3,7,8),true,(121781/1000000)⟩, ⟨areaIndex (3,4,7),true,(158749/500000)⟩,
   ⟨areaIndex (3,4,7),false,(652951/1000000)⟩, ⟨areaIndex (5,7,8),true,(99889/1000000)⟩, ⟨areaIndex (2,4,8),true,(126977/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(78489/500000)⟩, ⟨areaIndex (1,4,8),true,(138313/1000000)⟩, ⟨areaIndex (3,4,8),true,(51359/500000)⟩,
   ⟨areaIndex (2,5,7),true,(33737/250000)⟩, ⟨areaIndex (2,4,7),true,(123621/1000000)⟩, ⟨areaIndex (2,3,8),true,(15389/50000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[12, 1, 151, 157, 6, 14, 17],⟨areaIndex (0,5,7),true,(169649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[13, 2, 152, 158, 103, 162, 8],⟨areaIndex (1,4,7),true,(122407/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[14, 3, 153, 159, 161, 7],⟨areaIndex (2,4,7),true,(30907/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[6, 144, 4, 11, 17, 168, 2],⟨areaIndex (0,5,8),true,(137941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[7, 145, 5, 12, 19, 97, 13],⟨areaIndex (2,5,8),true,(196429/1000000)⟩⟩, .regular ⟨.polynomial 18,[156, 9],⟨areaIndex (2,3,5),true,(699739/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[172, 2, 152],⟨areaIndex (0,3,5),true,(323941/1000000)⟩⟩, .regular ⟨.polynomial 0,[140, 164, 4],⟨areaIndex (3,4,7),false,(40809/62500)⟩⟩,
   .regular ⟨.polynomial 20,[123, 3, 154],⟨areaIndex (2,3,8),false,(617571/1000000)⟩⟩, .regular ⟨.polynomial 21,[166, 160, 10],⟨areaIndex (2,3,8),true,(307781/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[18, 11, 151],⟨areaIndex (3,4,7),true,(317499/1000000)⟩⟩, .regular ⟨.polynomial 4,[170, 162, 168, 16, 2],⟨areaIndex (2,4,7),true,(12363/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(12363/100000)⟩, ⟨areaIndex (3,4,7),true,(317499/1000000)⟩, ⟨areaIndex (2,3,8),true,(307781/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(617571/1000000)⟩, ⟨areaIndex (3,4,7),false,(40809/62500)⟩, ⟨areaIndex (0,3,5),true,(323941/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(699739/1000000)⟩, ⟨areaIndex (2,5,8),true,(196429/1000000)⟩, ⟨areaIndex (0,5,8),true,(137941/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(30907/250000)⟩, ⟨areaIndex (1,4,7),true,(122407/500000)⟩, ⟨areaIndex (0,5,7),true,(169649/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 22,[6, 163, 169, 7, 3],⟨areaIndex (2,5,7),true,(134953/1000000)⟩⟩, .regular ⟨.polynomial 7,[174, 154, 11, 21, 5],⟨areaIndex (1,4,8),true,(34581/250000)⟩⟩,
   .regular ⟨.polynomial 9,[185, 8, 7, 130, 149],⟨areaIndex (0,2,5),true,(156997/1000000)⟩⟩, .regular ⟨.polynomial 24,[3, 161, 156, 9, 166, 164, 15],⟨areaIndex (2,4,8),true,(126987/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[149, 173, 4],⟨areaIndex (3,4,7),false,(326471/500000)⟩⟩, .regular ⟨.polynomial 16,[11],⟨areaIndex (3,4,5),false,(300261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[151, 7, 6, 175, 133, 167],⟨areaIndex (3,5,7),false,(6711/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, false⟩,[134, 165, 14, 9, 156, 155, 179],⟨areaIndex (1,4,8),false,(542889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[11, 21, 171, 177, 5, 13, 16],⟨areaIndex (0,5,7),true,(42427/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[12, 22, 172, 178, 123, 182, 7],⟨areaIndex (1,4,7),true,(244823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[5, 163, 23, 30, 15, 187, 1],⟨areaIndex (0,5,8),true,(3449/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[6, 164, 24, 31, 184, 1],⟨areaIndex (1,4,8),true,(69163/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(69163/500000)⟩, ⟨areaIndex (0,5,8),true,(3449/25000)⟩, ⟨areaIndex (1,4,7),true,(244823/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(42427/250000)⟩, ⟨areaIndex (1,4,8),false,(542889/1000000)⟩, ⟨areaIndex (3,5,7),false,(6711/10000)⟩,
   ⟨areaIndex (3,4,5),false,(300261/1000000)⟩, ⟨areaIndex (3,4,7),false,(326471/500000)⟩, ⟨areaIndex (2,4,8),true,(126987/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(156997/1000000)⟩, ⟨areaIndex (1,4,8),true,(34581/250000)⟩, ⟨areaIndex (2,5,7),true,(134953/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[7, 165, 25, 32, 18, 117, 11],⟨areaIndex (2,5,8),true,(12277/62500)⟩⟩, .regular ⟨.polynomial 19,[191, 2, 171],⟨areaIndex (0,3,5),true,(8099/25000)⟩⟩,
   .regular ⟨.polynomial 20,[141, 1, 172],⟨areaIndex (2,3,8),false,(19299/31250)⟩⟩, .regular ⟨.polynomial 4,[186, 178, 184, 11, 0],⟨areaIndex (2,4,7),true,(123633/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[22, 179, 185, 3, 1],⟨areaIndex (2,5,7),true,(26991/200000)⟩⟩, .regular ⟨.polynomial 9,[200, 23, 3, 145, 164],⟨areaIndex (0,2,5),true,(157003/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[2, 176, 171, 24, 181, 179, 11],⟨areaIndex (2,4,8),true,(126989/1000000)⟩⟩, .regular ⟨.polynomial 12,[164, 188, 3],⟨areaIndex (3,4,7),false,(652939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[5, 33, 183, 189, 2, 6, 9],⟨areaIndex (0,5,7),true,(6789/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[6, 34, 184, 190, 135, 194, 9],⟨areaIndex (1,4,7),true,(9793/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 175, 35, 42, 8, 199, 1],⟨areaIndex (0,5,8),true,(68983/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[3, 176, 36, 43, 196, 1],⟨areaIndex (1,4,8),true,(138327/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(138327/1000000)⟩, ⟨areaIndex (0,5,8),true,(68983/500000)⟩, ⟨areaIndex (1,4,7),true,(9793/40000)⟩,
   ⟨areaIndex (0,5,7),true,(6789/40000)⟩, ⟨areaIndex (3,4,7),false,(652939/1000000)⟩, ⟨areaIndex (2,4,8),true,(126989/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(157003/1000000)⟩, ⟨areaIndex (2,5,7),true,(26991/200000)⟩, ⟨areaIndex (2,4,7),true,(123633/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(19299/31250)⟩, ⟨areaIndex (0,3,5),true,(8099/25000)⟩, ⟨areaIndex (2,5,8),true,(12277/62500)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[4, 177, 37, 44, 30, 129, 7],⟨areaIndex (2,5,8),true,(196433/1000000)⟩⟩, .regular ⟨.polynomial 19,[203, 2, 183],⟨areaIndex (0,3,5),true,(161983/500000)⟩⟩,
   .regular ⟨.polynomial 20,[153, 1, 184],⟨areaIndex (2,3,8),false,(617567/1000000)⟩⟩, .regular ⟨.polynomial 26,[201, 2, 155, 29, 154],⟨areaIndex (1,2,8),true,(1551/10000)⟩⟩,
   .regular ⟨.polynomial 9,[211, 34, 2, 156, 175],⟨areaIndex (0,2,5),true,(31401/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[2, 42, 192, 198, 0, 3, 6],⟨areaIndex (0,5,7),true,(16973/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[3, 43, 193, 199, 144, 203, 6],⟨areaIndex (1,4,7),true,(122413/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[11, 184, 44, 51, 5, 208, 1],⟨areaIndex (0,5,8),true,(8623/62500)⟩⟩,
   .regular ⟨.polynomial 19,[210, 0, 190],⟨areaIndex (0,3,5),true,(5062/15625)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(5062/15625)⟩, ⟨areaIndex (0,5,8),true,(8623/62500)⟩, ⟨areaIndex (1,4,7),true,(122413/500000)⟩,
   ⟨areaIndex (0,5,7),true,(16973/100000)⟩, ⟨areaIndex (0,2,5),true,(31401/200000)⟩, ⟨areaIndex (1,2,8),true,(1551/10000)⟩,
   ⟨areaIndex (2,3,8),false,(617567/1000000)⟩, ⟨areaIndex (0,3,5),true,(161983/500000)⟩, ⟨areaIndex (2,5,8),true,(196433/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(5062/15625)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (1,2,8),true,(1551/10000)⟩, ⟨areaIndex (1,4,7),true,(122413/500000)⟩, ⟨areaIndex (1,4,8),false,(542889/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(307781/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(123633/1000000)⟩, ⟨areaIndex (2,4,8),true,(126989/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(300261/1000000)⟩, ⟨areaIndex (3,4,7),true,(317499/1000000)⟩, ⟨areaIndex (3,4,8),true,(51359/500000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state14.contains) = true := by decide +kernel
  intro e he
  exact hb15 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmppStage0
