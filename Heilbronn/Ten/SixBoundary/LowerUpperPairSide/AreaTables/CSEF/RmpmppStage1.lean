module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmpmpp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(33361/50000)), ((105659/1000000),(147501/500000)), ((206633/500000),(881867/1000000)), ((606037/1000000),(907/1000)), ((105659/1000000),(147501/500000)), ((613011/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((70097/200000),(860023/1000000)), ((119811/1000000),(619533/1000000)), ((34163/125000),(186399/250000)), ((172849/500000),(867829/1000000)), ((308151/500000),(1)), ((119813/1000000),(46781/62500))]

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
  [⟨areaIndex (2,3,8),false,(654485884257/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(480783131/500000000)⟩, ⟨areaIndex (2,3,4),false,(865733549/1000000000)⟩,
   ⟨areaIndex (1,4,5),false,(147501/500000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(105659/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,4,5),true,(105659/1000000)⟩, ⟨areaIndex (1,3,5),true,(152738414013/250000000000)⟩,
   ⟨areaIndex (1,3,4),true,(352499/500000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (654485884257/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (480783131/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (147501/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (152738414013/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (352499/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .six 4 7 2 3 5 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 7 8 2 3 4 5

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .affine (2,3,4,7)

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (3,4,7,8)

def clause7 : Clause := [(relation7.index facts true).getD []]

def terms8 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause8 : Clause := [(terms8.index facts).getD []]

theorem clause8_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause8).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms9 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause9 : Clause := [(terms9.index facts).getD []]

theorem clause9_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause9).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms10 : SignedPoly := [((1),[(1,2,5),(1,4,5)]), ((-110889/40000),[(1,2,5)]), ((110889/40000),[(1,2,4)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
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
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms11 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation12 : Relation := .fan (2,3,5) 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .fan (2,3,8) 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 5 2 4 7 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (3,4,7) 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 4 8 1 2 3 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   clause8_holds S hs,
   clause9_holds S hs,
   clause10_holds S hs,
   clause11_holds S hs,
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 19, 16],⟨areaIndex (3,4,7),false,(339867/500000)⟩⟩, .regular ⟨.polynomial 1,[22, 15, 20, 16, 1],⟨areaIndex (2,4,7),true,(111829/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[23, 13, 20, 14, 3],⟨areaIndex (3,4,8),true,(18821/200000)⟩⟩, .regular ⟨.polynomial 3,[24, 9, 1, 0, 2],⟨areaIndex (2,4,8),true,(110433/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[24, 10, 15, 2, 22, 12, 3],⟨areaIndex (2,5,8),true,(18553/125000)⟩⟩, .regular ⟨.polynomial 5,[17, 19, 22, 15, 25, 11, 7],⟨areaIndex (5,7,8),true,(23973/250000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 25, 4],⟨areaIndex (3,4,7),false,(132181/200000)⟩⟩, .regular ⟨.polynomial 7,[4, 17, 13],⟨areaIndex (3,4,7),true,(56021/200000)⟩⟩,
   .regular ⟨.polynomial 8,[33],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 9,[21],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[15, 23, 36, 38, 37, 28, 19],⟨areaIndex (3,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[13, 3, 9, 30, 1, 23],⟨areaIndex (3,5,7),false,(341209/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(341209/500000)⟩, ⟨areaIndex (3,7,8),true,(4717/40000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(56021/200000)⟩, ⟨areaIndex (3,4,7),false,(132181/200000)⟩,
   ⟨areaIndex (5,7,8),true,(23973/250000)⟩, ⟨areaIndex (2,5,8),true,(18553/125000)⟩, ⟨areaIndex (2,4,8),true,(110433/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(18821/200000)⟩, ⟨areaIndex (2,4,7),true,(111829/1000000)⟩, ⟨areaIndex (3,4,7),false,(339867/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[2, 23, 7, 30, 33, 24],⟨areaIndex (3,4,8),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[13, 2, 27, 32, 34, 9],⟨areaIndex (2,4,7),true,(57153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[14, 3, 28, 33, 34, 9],⟨areaIndex (2,5,7),true,(23941/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[8, 21, 4, 2, 36, 1],⟨areaIndex (2,4,8),true,(3591/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[9, 22, 5, 3, 36, 33, 1],⟨areaIndex (2,5,8),true,(23821/125000)⟩⟩, .support 10 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [8, 20] ⟨areaIndex (1,2,4),true,(24931/100000)⟩,
   .regular ⟨.polynomial 11,[32, 12],⟨areaIndex (2,3,5),true,(347871/500000)⟩⟩, .regular ⟨.polynomial 12,[9, 2, 30],⟨areaIndex (2,3,8),false,(77929/125000)⟩⟩,
   .regular ⟨.polynomial 13,[39, 34, 9],⟨areaIndex (2,3,8),true,(12157/40000)⟩⟩, .regular ⟨.polynomial 1,[42, 35, 40, 5, 1],⟨areaIndex (2,4,7),true,(30167/250000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 36, 41, 5, 2],⟨areaIndex (2,5,7),true,(66107/500000)⟩⟩, .regular ⟨.polynomial 2,[44, 34, 2, 35, 13],⟨areaIndex (3,4,8),true,(102323/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(102323/1000000)⟩, ⟨areaIndex (2,5,7),true,(66107/500000)⟩, ⟨areaIndex (2,4,7),true,(30167/250000)⟩,
   ⟨areaIndex (2,3,8),true,(12157/40000)⟩, ⟨areaIndex (2,3,8),false,(77929/125000)⟩, ⟨areaIndex (2,3,5),true,(347871/500000)⟩,
   ⟨areaIndex (1,2,4),true,(24931/100000)⟩, ⟨areaIndex (2,5,8),true,(23821/125000)⟩, ⟨areaIndex (2,4,8),true,(3591/31250)⟩,
   ⟨areaIndex (2,5,7),true,(23941/200000)⟩, ⟨areaIndex (2,4,7),true,(57153/500000)⟩, ⟨areaIndex (3,4,8),true,(99767/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 15,[6, 36, 46, 45, 28],⟨areaIndex (2,4,5),true,(21583/200000)⟩⟩, .regular ⟨.polynomial 16,[3, 36, 31, 6, 39, 37, 13],⟨areaIndex (2,4,8),true,(61967/500000)⟩⟩,
   .regular ⟨.polynomial 5,[38, 40, 1, 15, 7, 32, 28],⟨areaIndex (5,7,8),true,(24857/250000)⟩⟩, .regular ⟨.polynomial 6,[29, 46, 5],⟨areaIndex (3,4,7),false,(326033/500000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 17, 34],⟨areaIndex (3,4,7),true,(9789/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[34, 42, 55, 57, 56, 8, 38],⟨areaIndex (3,7,8),true,(24253/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[32, 1, 8, 49, 20, 42],⟨areaIndex (3,5,7),false,(673157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[3, 37, 1, 7, 12, 6, 8],⟨areaIndex (2,5,8),true,(97783/500000)⟩⟩,
   .regular ⟨.polynomial 11,[46, 5],⟨areaIndex (2,3,5),true,(349639/500000)⟩⟩, .regular ⟨.polynomial 12,[23, 1, 44],⟨areaIndex (2,3,8),false,(309217/500000)⟩⟩,
   .regular ⟨.polynomial 13,[53, 48, 4],⟨areaIndex (2,3,8),true,(61453/200000)⟩⟩, .regular ⟨.polynomial 1,[56, 49, 54, 9, 1],⟨areaIndex (2,4,7),true,(123/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(123/1000)⟩, ⟨areaIndex (2,3,8),true,(61453/200000)⟩, ⟨areaIndex (2,3,8),false,(309217/500000)⟩,
   ⟨areaIndex (2,3,5),true,(349639/500000)⟩, ⟨areaIndex (2,5,8),true,(97783/500000)⟩, ⟨areaIndex (3,5,7),false,(673157/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(24253/200000)⟩, ⟨areaIndex (3,4,7),true,(9789/31250)⟩, ⟨areaIndex (3,4,7),false,(326033/500000)⟩,
   ⟨areaIndex (5,7,8),true,(24857/250000)⟩, ⟨areaIndex (2,4,8),true,(61967/500000)⟩, ⟨areaIndex (2,4,5),true,(21583/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 14,[3, 50, 55, 4, 2],⟨areaIndex (2,5,7),true,(67283/500000)⟩⟩, .regular ⟨.polynomial 2,[58, 48, 2, 49, 27],⟨areaIndex (3,4,8),true,(20533/200000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 49, 44, 5, 52, 50, 7],⟨areaIndex (2,4,8),true,(2529/20000)⟩⟩, .regular ⟨.polynomial 5,[51, 53, 14, 9, 6, 45, 41],⟨areaIndex (5,7,8),true,(4009/40000)⟩⟩,
   .regular ⟨.polynomial 6,[42, 59, 4],⟨areaIndex (3,4,7),false,(324867/500000)⟩⟩, .regular ⟨.polynomial 7,[3, 11, 47],⟨areaIndex (3,4,7),true,(31693/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[47, 55, 68, 70, 69, 7, 51],⟨areaIndex (3,7,8),true,(7607/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[45, 1, 7, 62, 33, 55],⟨areaIndex (3,5,7),false,(335357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[3, 50, 1, 6, 11, 19, 7],⟨areaIndex (2,5,8),true,(196771/1000000)⟩⟩, .regular ⟨.polynomial 11,[59, 5],⟨areaIndex (2,3,5),true,(28003/40000)⟩⟩,
   .regular ⟨.polynomial 12,[36, 1, 57],⟨areaIndex (2,3,8),false,(617229/1000000)⟩⟩, .regular ⟨.polynomial 13,[66, 61, 4],⟨areaIndex (2,3,8),true,(4808/15625)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(4808/15625)⟩, ⟨areaIndex (2,3,8),false,(617229/1000000)⟩, ⟨areaIndex (2,3,5),true,(28003/40000)⟩,
   ⟨areaIndex (2,5,8),true,(196771/1000000)⟩, ⟨areaIndex (3,5,7),false,(335357/500000)⟩, ⟨areaIndex (3,7,8),true,(7607/62500)⟩,
   ⟨areaIndex (3,4,7),true,(31693/100000)⟩, ⟨areaIndex (3,4,7),false,(324867/500000)⟩, ⟨areaIndex (5,7,8),true,(4009/40000)⟩,
   ⟨areaIndex (2,4,8),true,(2529/20000)⟩, ⟨areaIndex (3,4,8),true,(20533/200000)⟩, ⟨areaIndex (2,5,7),true,(67283/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 1,[69, 62, 67, 9, 1],⟨areaIndex (2,4,7),true,(6181/50000)⟩⟩, .regular ⟨.polynomial 14,[3, 63, 68, 4, 2],⟨areaIndex (2,5,7),true,(13513/100000)⟩⟩,
   .regular ⟨.polynomial 2,[71, 61, 2, 62, 40],⟨areaIndex (3,4,8),true,(102711/1000000)⟩⟩, .regular ⟨.polynomial 16,[2, 62, 57, 5, 65, 63, 7],⟨areaIndex (2,4,8),true,(127107/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[64, 66, 27, 9, 6, 58, 54],⟨areaIndex (5,7,8),true,(50183/500000)⟩⟩, .regular ⟨.polynomial 6,[55, 72, 4],⟨areaIndex (3,4,7),false,(324557/500000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 11, 60],⟨areaIndex (3,4,7),true,(317423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[60, 68, 81, 83, 82, 7, 64],⟨areaIndex (3,7,8),true,(30443/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[58, 1, 7, 75, 46, 68],⟨areaIndex (3,5,7),false,(134013/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[3, 63, 1, 6, 11, 32, 7],⟨areaIndex (2,5,8),true,(197061/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[72, 5],⟨areaIndex (2,3,5),true,(87527/125000)⟩⟩, .regular ⟨.polynomial 12,[49, 1, 70],⟨areaIndex (2,3,8),false,(616939/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(616939/1000000)⟩, ⟨areaIndex (2,3,5),true,(87527/125000)⟩, ⟨areaIndex (2,5,8),true,(197061/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(134013/200000)⟩, ⟨areaIndex (3,7,8),true,(30443/250000)⟩, ⟨areaIndex (3,4,7),true,(317423/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(324557/500000)⟩, ⟨areaIndex (5,7,8),true,(50183/500000)⟩, ⟨areaIndex (2,4,8),true,(127107/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(102711/1000000)⟩, ⟨areaIndex (2,5,7),true,(13513/100000)⟩, ⟨areaIndex (2,4,7),true,(6181/50000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 13,[79, 74, 4],⟨areaIndex (2,3,8),true,(76943/250000)⟩⟩, .regular ⟨.polynomial 1,[82, 75, 80, 9, 1],⟨areaIndex (2,4,7),true,(123777/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 76, 81, 4, 2],⟨areaIndex (2,5,7),true,(135259/1000000)⟩⟩, .regular ⟨.polynomial 2,[84, 74, 2, 75, 53],⟨areaIndex (3,4,8),true,(102717/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 75, 70, 5, 78, 76, 7],⟨areaIndex (2,4,8),true,(127271/1000000)⟩⟩, .regular ⟨.polynomial 5,[77, 79, 40, 9, 6, 71, 67],⟨areaIndex (5,7,8),true,(25097/250000)⟩⟩,
   .regular ⟨.polynomial 6,[68, 85, 4],⟨areaIndex (3,4,7),false,(648957/1000000)⟩⟩, .regular ⟨.polynomial 7,[3, 11, 73],⟨areaIndex (3,4,7),true,(317489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[73, 81, 94, 96, 95, 7, 77],⟨areaIndex (3,7,8),true,(6089/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[71, 1, 7, 88, 59, 81],⟨areaIndex (3,5,7),false,(6699/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[3, 76, 1, 6, 11, 45, 7],⟨areaIndex (2,5,8),true,(197123/1000000)⟩⟩, .regular ⟨.polynomial 11,[85, 5],⟨areaIndex (2,3,5),true,(350119/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(350119/500000)⟩, ⟨areaIndex (2,5,8),true,(197123/1000000)⟩, ⟨areaIndex (3,5,7),false,(6699/10000)⟩,
   ⟨areaIndex (3,7,8),true,(6089/50000)⟩, ⟨areaIndex (3,4,7),true,(317489/1000000)⟩, ⟨areaIndex (3,4,7),false,(648957/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(25097/250000)⟩, ⟨areaIndex (2,4,8),true,(127271/1000000)⟩, ⟨areaIndex (3,4,8),true,(102717/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(135259/1000000)⟩, ⟨areaIndex (2,4,7),true,(123777/1000000)⟩, ⟨areaIndex (2,3,8),true,(76943/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 12,[62, 1, 83],⟨areaIndex (2,3,8),false,(616877/1000000)⟩⟩, .regular ⟨.polynomial 13,[92, 87, 4],⟨areaIndex (2,3,8),true,(15389/50000)⟩⟩,
   .regular ⟨.polynomial 1,[95, 88, 93, 9, 1],⟨areaIndex (2,4,7),true,(61907/500000)⟩⟩, .regular ⟨.polynomial 14,[3, 89, 94, 4, 2],⟨areaIndex (2,5,7),true,(27057/200000)⟩⟩,
   .regular ⟨.polynomial 2,[97, 87, 2, 88, 66],⟨areaIndex (3,4,8),true,(51359/500000)⟩⟩, .regular ⟨.polynomial 16,[2, 88, 83, 5, 91, 89, 7],⟨areaIndex (2,4,8),true,(127311/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[90, 92, 53, 9, 6, 84, 80],⟨areaIndex (5,7,8),true,(12549/125000)⟩⟩, .regular ⟨.polynomial 6,[81, 98, 4],⟨areaIndex (3,4,7),false,(16223/25000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 11, 86],⟨areaIndex (3,4,7),true,(158749/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[86, 94, 107, 109, 108, 7, 90],⟨areaIndex (3,7,8),true,(121781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[84, 1, 7, 101, 72, 94],⟨areaIndex (3,5,7),false,(669861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[3, 89, 1, 6, 11, 58, 7],⟨areaIndex (2,5,8),true,(12321/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(12321/62500)⟩, ⟨areaIndex (3,5,7),false,(669861/1000000)⟩, ⟨areaIndex (3,7,8),true,(121781/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(158749/500000)⟩, ⟨areaIndex (3,4,7),false,(16223/25000)⟩, ⟨areaIndex (5,7,8),true,(12549/125000)⟩,
   ⟨areaIndex (2,4,8),true,(127311/1000000)⟩, ⟨areaIndex (3,4,8),true,(51359/500000)⟩, ⟨areaIndex (2,5,7),true,(27057/200000)⟩,
   ⟨areaIndex (2,4,7),true,(61907/500000)⟩, ⟨areaIndex (2,3,8),true,(15389/50000)⟩, ⟨areaIndex (2,3,8),false,(616877/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 11,[98, 5],⟨areaIndex (2,3,5),true,(350121/500000)⟩⟩, .regular ⟨.polynomial 12,[75, 1, 96],⟨areaIndex (2,3,8),false,(19277/31250)⟩⟩,
   .regular ⟨.polynomial 13,[105, 100, 4],⟨areaIndex (2,3,8),true,(307781/1000000)⟩⟩, .regular ⟨.polynomial 17,[10, 5, 93],⟨areaIndex (3,4,7),true,(317499/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[109, 102, 107, 10, 2],⟨areaIndex (2,4,7),true,(61911/500000)⟩⟩, .regular ⟨.polynomial 14,[4, 103, 108, 5, 3],⟨areaIndex (2,5,7),true,(135291/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 101, 96, 5, 104, 102, 7],⟨areaIndex (2,4,8),true,(3183/25000)⟩⟩, .regular ⟨.polynomial 9,[6],⟨areaIndex (3,4,5),false,(149879/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[94, 4, 3, 111, 82, 104],⟨areaIndex (3,5,7),false,(669853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[7, 11, 107, 112, 114, 2],⟨areaIndex (2,4,7),true,(7739/62500)⟩⟩,
   .regular ⟨.polynomial 0,[96, 113, 0],⟨areaIndex (3,4,7),false,(64891/100000)⟩⟩, .regular ⟨.polynomial 16,[1, 106, 101, 10, 109, 107, 2],⟨areaIndex (2,4,8),true,(63661/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(63661/500000)⟩, ⟨areaIndex (3,4,7),false,(64891/100000)⟩, ⟨areaIndex (2,4,7),true,(7739/62500)⟩,
   ⟨areaIndex (3,5,7),false,(669853/1000000)⟩, ⟨areaIndex (3,4,5),false,(149879/500000)⟩, ⟨areaIndex (2,4,8),true,(3183/25000)⟩,
   ⟨areaIndex (2,5,7),true,(135291/1000000)⟩, ⟨areaIndex (2,4,7),true,(61911/500000)⟩, ⟨areaIndex (3,4,7),true,(317499/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(307781/1000000)⟩, ⟨areaIndex (2,3,8),false,(19277/31250)⟩, ⟨areaIndex (2,3,5),true,(350121/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 18,[121, 103, 119, 0, 87, 19, 86],⟨areaIndex (1,4,8),true,(9123/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[2, 103, 15, 20, 12, 72, 7],⟨areaIndex (2,5,8),true,(197139/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[88, 0, 109],⟨areaIndex (2,3,8),false,(616861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[0, 17, 113, 118, 81, 123, 2],⟨areaIndex (1,4,7),true,(250651/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(250651/1000000)⟩, ⟨areaIndex (2,3,8),false,(616861/1000000)⟩, ⟨areaIndex (2,5,8),true,(197139/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(9123/62500)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(250651/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(307781/1000000)⟩, ⟨areaIndex (2,4,8),true,(63661/500000)⟩, ⟨areaIndex (3,4,5),false,(149879/500000)⟩,
   ⟨areaIndex (3,4,7),true,(317499/1000000)⟩, ⟨areaIndex (3,4,8),true,(51359/500000)⟩]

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
  have hsub : exported.all (state8.contains) = true := by decide +kernel
  intro e he
  exact hb9 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmppStage1
