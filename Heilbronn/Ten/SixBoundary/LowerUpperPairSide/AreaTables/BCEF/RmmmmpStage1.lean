module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmmmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((161891/1000000),(674759/1000000)), ((111777/1000000),(290201/1000000)), ((11593/25000),(881577/1000000)), ((87073/125000),(907/1000)), ((111777/1000000),(290201/1000000)), ((87073/125000),(993029/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((181027/500000),(410703/500000)), ((12081/100000),(551037/1000000)), ((241511/500000),(899513/1000000)), ((362431/1000000),(790663/1000000)), ((634539/1000000),(1)), ((12081/100000),(727867/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (0,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,8) true, Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(855492301/1000000000)⟩, ⟨areaIndex (1,4,5),false,(290201/1000000)⟩, ⟨areaIndex (1,3,5),false,(983412936467/1000000000000)⟩,
   ⟨areaIndex (1,3,4),false,(888223/1000000)⟩, ⟨areaIndex (1,2,4),false,(3849/5000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,1,3),false,(742155570441/1000000000000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(111777/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(709799/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(173519/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(257844429559/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(226243293263/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,8),true,(50306337091/500000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(111777/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (855492301/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (290201/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (983412936467/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (888223/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (3849/5000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (742155570441/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (111777/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (709799/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (173519/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (257844429559/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (226243293263/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (50306337091/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (111777/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 1 3 2 4 7 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 2 4 0 1 3 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 2 7 1 3 4 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (0,1,3,8)

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (1,2,3,7)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (2,4,7,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def terms10 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms11 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((1),[(1,2,5),(1,4,5)]), ((-110889/40000),[(1,2,5)]), ((110889/40000),[(1,2,4)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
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
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation13 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 5 0 2 3 4

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,3,4,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (2,3,4) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .fan (1,2,3) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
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
   clause10_holds S hs,
   clause11_holds S hs,
   clause12_holds S hs,
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[30, 26, 18],⟨areaIndex (0,1,3),true,(71653/250000)⟩⟩, .regular ⟨.polynomial 1,[4, 19, 10],⟨areaIndex (1,4,8),false,(702223/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[29, 20, 28, 22, 8],⟨areaIndex (3,4,8),true,(15157/125000)⟩⟩, .regular ⟨.polynomial 3,[35, 13, 28, 23, 4],⟨areaIndex (0,3,4),true,(32911/125000)⟩⟩,
   .regular ⟨.polynomial 4,[17, 22, 15, 24, 16, 23, 9],⟨areaIndex (4,7,8),true,(144967/1000000)⟩⟩, .regular ⟨.polynomial 5,[4, 17, 23, 33, 31, 29, 5],⟨areaIndex (0,1,8),true,(13693/100000)⟩⟩,
   .regular ⟨.polynomial 6,[26, 17, 3, 29, 24, 19, 4],⟨areaIndex (2,3,7),true,(61189/500000)⟩⟩, .regular ⟨.polynomial 7,[1, 33, 25],⟨areaIndex (0,1,3),true,(32293/100000)⟩⟩,
   .regular ⟨.polynomial 8,[31, 27, 1],⟨areaIndex (1,2,3),true,(154189/500000)⟩⟩, .regular ⟨.polynomial 9,[22, 20, 4],⟨areaIndex (2,4,8),true,(330967/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[1],⟨areaIndex (1,2,5),true,(154189/500000)⟩⟩, .regular ⟨.polynomial 11,[26],⟨areaIndex (2,4,5),false,(153/500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (1,2,5),true,(154189/500000)⟩, ⟨areaIndex (2,4,8),true,(330967/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(154189/500000)⟩, ⟨areaIndex (0,1,3),true,(32293/100000)⟩, ⟨areaIndex (2,3,7),true,(61189/500000)⟩,
   ⟨areaIndex (0,1,8),true,(13693/100000)⟩, ⟨areaIndex (4,7,8),true,(144967/1000000)⟩, ⟨areaIndex (0,3,4),true,(32911/125000)⟩,
   ⟨areaIndex (3,4,8),true,(15157/125000)⟩, ⟨areaIndex (1,4,8),false,(702223/1000000)⟩, ⟨areaIndex (0,1,3),true,(71653/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,1,4, false⟩,[18, 30, 38, 6, 44, 15],⟨areaIndex (1,4,8),false,(651609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[19, 31, 39, 7, 42, 4],⟨areaIndex (2,3,8),true,(15701/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[20, 32, 40, 8, 10, 34],⟨areaIndex (3,4,8),true,(60969/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[15, 0, 5, 1, 48, 7, 47],⟨areaIndex (0,1,8),true,(18471/100000)⟩⟩,
   .support 12 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [5, 17] ⟨areaIndex (1,2,4),true,(4314/15625)⟩, .regular ⟨.polynomial 0,[1, 43, 35],⟨areaIndex (0,1,3),true,(37071/100000)⟩⟩,
   .regular ⟨.polynomial 13,[46, 28, 43, 33, 6],⟨areaIndex (0,3,4),true,(279681/1000000)⟩⟩, .regular ⟨.polynomial 4,[32, 37, 30, 39, 9, 38, 24],⟨areaIndex (4,7,8),true,(151931/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[49, 37, 35, 51, 1, 9, 22],⟨areaIndex (0,2,4),true,(116107/500000)⟩⟩, .regular ⟨.polynomial 5,[3, 11, 39, 0, 47, 4, 21],⟨areaIndex (0,1,8),true,(7947/40000)⟩⟩,
   .regular ⟨.polynomial 6,[42, 33, 7, 45, 40, 35, 9],⟨areaIndex (2,3,7),true,(131981/1000000)⟩⟩, .regular ⟨.polynomial 7,[1, 49, 41],⟨areaIndex (0,1,3),true,(15387/40000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(15387/40000)⟩, ⟨areaIndex (2,3,7),true,(131981/1000000)⟩, ⟨areaIndex (0,1,8),true,(7947/40000)⟩,
   ⟨areaIndex (0,2,4),true,(116107/500000)⟩, ⟨areaIndex (4,7,8),true,(151931/1000000)⟩, ⟨areaIndex (0,3,4),true,(279681/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(37071/100000)⟩, ⟨areaIndex (1,2,4),true,(4314/15625)⟩, ⟨areaIndex (0,1,8),true,(18471/100000)⟩,
   ⟨areaIndex (3,4,8),true,(60969/500000)⟩, ⟨areaIndex (2,3,8),true,(15701/125000)⟩, ⟨areaIndex (1,4,8),false,(651609/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 8,[47, 43, 1],⟨areaIndex (1,2,3),true,(317981/1000000)⟩⟩, .regular ⟨.polynomial 15,[25, 2, 38],⟨areaIndex (3,4,7),false,(39407/62500)⟩⟩,
   .regular ⟨.polynomial 9,[39, 37, 6],⟨areaIndex (2,4,8),true,(337931/1000000)⟩⟩, .regular ⟨.polynomial 10,[2],⟨areaIndex (1,2,5),true,(317981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[34, 46, 54, 6, 57, 3],⟨areaIndex (2,3,8),true,(31703/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[35, 47, 55, 7, 8, 12, 29],⟨areaIndex (2,4,8),false,(36087/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[36, 48, 56, 8, 11, 50],⟨areaIndex (3,4,8),true,(15499/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[31, 0, 4, 2, 64, 7, 63],⟨areaIndex (0,1,8),true,(105499/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[2, 12, 43, 45, 47, 3],⟨areaIndex (2,3,7),true,(132207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[7, 13, 41, 2, 48, 0],⟨areaIndex (2,3,8),true,(128363/1000000)⟩⟩,
   .support 12 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [6, 35] ⟨areaIndex (1,2,4),true,(142347/500000)⟩, .regular ⟨.polynomial 0,[3, 61, 53],⟨areaIndex (0,1,3),true,(198499/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(198499/500000)⟩, ⟨areaIndex (1,2,4),true,(142347/500000)⟩, ⟨areaIndex (2,3,8),true,(128363/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(132207/1000000)⟩, ⟨areaIndex (0,1,8),true,(105499/500000)⟩, ⟨areaIndex (3,4,8),true,(15499/125000)⟩,
   ⟨areaIndex (2,4,8),false,(36087/62500)⟩, ⟨areaIndex (2,3,8),true,(31703/250000)⟩, ⟨areaIndex (1,2,5),true,(317981/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(337931/1000000)⟩, ⟨areaIndex (3,4,7),false,(39407/62500)⟩, ⟨areaIndex (1,2,3),true,(317981/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 16,[36, 3, 49],⟨areaIndex (3,4,7),false,(315143/500000)⟩⟩, .regular ⟨.polynomial 17,[1, 54, 68, 57, 39],⟨areaIndex (0,1,4),true,(14031/125000)⟩⟩,
   .regular ⟨.polynomial 18,[53, 49, 4, 51, 8],⟨areaIndex (2,3,7),true,(132457/1000000)⟩⟩, .regular ⟨.polynomial 19,[54, 47, 0, 8, 2],⟨areaIndex (2,3,8),true,(64229/500000)⟩⟩,
   .regular ⟨.polynomial 13,[19, 50, 65, 55, 28],⟨areaIndex (0,3,4),true,(35187/125000)⟩⟩, .regular ⟨.polynomial 4,[54, 59, 52, 61, 14, 60, 46],⟨areaIndex (4,7,8),true,(4777/31250)⟩⟩,
   .regular ⟨.polynomial 14,[71, 59, 57, 73, 1, 14, 44],⟨areaIndex (0,2,4),true,(58883/250000)⟩⟩, .regular ⟨.polynomial 5,[7, 16, 61, 0, 69, 8, 43],⟨areaIndex (0,1,8),true,(53343/250000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 70, 62],⟨areaIndex (0,1,3),true,(99843/250000)⟩⟩, .regular ⟨.polynomial 8,[68, 64, 6],⟨areaIndex (1,2,3),true,(318457/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[46, 7, 59],⟨areaIndex (3,4,7),false,(157509/250000)⟩⟩, .regular ⟨.polynomial 9,[60, 58, 5],⟨areaIndex (2,4,8),true,(21179/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(21179/62500)⟩, ⟨areaIndex (3,4,7),false,(157509/250000)⟩, ⟨areaIndex (1,2,3),true,(318457/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(99843/250000)⟩, ⟨areaIndex (0,1,8),true,(53343/250000)⟩, ⟨areaIndex (0,2,4),true,(58883/250000)⟩,
   ⟨areaIndex (4,7,8),true,(4777/31250)⟩, ⟨areaIndex (0,3,4),true,(35187/125000)⟩, ⟨areaIndex (2,3,8),true,(64229/500000)⟩,
   ⟨areaIndex (2,3,7),true,(132457/1000000)⟩, ⟨areaIndex (0,1,4),true,(14031/125000)⟩, ⟨areaIndex (3,4,7),false,(315143/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 10,[2],⟨areaIndex (1,2,5),true,(318457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[55, 67, 75, 5, 6, 14, 49],⟨areaIndex (2,4,8),false,(287949/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[56, 68, 76, 6, 9, 70],⟨areaIndex (3,4,8),true,(124219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[51, 0, 3, 11, 84, 6, 13],⟨areaIndex (0,1,8),true,(43449/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[2, 10, 63, 65, 67, 12],⟨areaIndex (2,3,7),true,(8301/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[6, 11, 61, 2, 68, 0],⟨areaIndex (2,3,8),true,(32157/250000)⟩⟩,
   .support 12 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [5, 55] ⟨areaIndex (1,2,4),true,(891/3125)⟩, .regular ⟨.polynomial 0,[3, 81, 73],⟨areaIndex (0,1,3),true,(80649/200000)⟩⟩,
   .regular ⟨.polynomial 16,[56, 3, 69],⟨areaIndex (3,4,7),false,(629677/1000000)⟩⟩, .regular ⟨.polynomial 17,[1, 74, 88, 77, 59],⟨areaIndex (0,1,4),true,(56479/500000)⟩⟩,
   .regular ⟨.polynomial 18,[73, 69, 4, 71, 8],⟨areaIndex (2,3,7),true,(132843/1000000)⟩⟩, .regular ⟨.polynomial 19,[74, 67, 0, 8, 2],⟨areaIndex (2,3,8),true,(64353/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(64353/500000)⟩, ⟨areaIndex (2,3,7),true,(132843/1000000)⟩, ⟨areaIndex (0,1,4),true,(56479/500000)⟩,
   ⟨areaIndex (3,4,7),false,(629677/1000000)⟩, ⟨areaIndex (0,1,3),true,(80649/200000)⟩, ⟨areaIndex (1,2,4),true,(891/3125)⟩,
   ⟨areaIndex (2,3,8),true,(32157/250000)⟩, ⟨areaIndex (2,3,7),true,(8301/62500)⟩, ⟨areaIndex (0,1,8),true,(43449/200000)⟩,
   ⟨areaIndex (3,4,8),true,(124219/1000000)⟩, ⟨areaIndex (2,4,8),false,(287949/500000)⟩, ⟨areaIndex (1,2,5),true,(318457/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 13,[17, 70, 85, 75, 48],⟨areaIndex (0,3,4),true,(35313/125000)⟩⟩, .regular ⟨.polynomial 4,[74, 79, 72, 81, 13, 80, 66],⟨areaIndex (4,7,8),true,(152989/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[91, 79, 77, 93, 1, 13, 64],⟨areaIndex (0,2,4),true,(47199/200000)⟩⟩, .regular ⟨.polynomial 8,[86, 82, 4],⟨areaIndex (1,2,3),true,(318843/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[64, 5, 77],⟨areaIndex (3,4,7),false,(12593/20000)⟩⟩, .regular ⟨.polynomial 9,[78, 76, 3],⟨areaIndex (2,4,8),true,(338989/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[2],⟨areaIndex (1,2,5),true,(318843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[73, 85, 93, 15, 4, 12, 67],⟨areaIndex (2,4,8),false,(575787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[74, 86, 94, 16, 7, 88],⟨areaIndex (3,4,8),true,(62173/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[69, 0, 3, 9, 102, 13, 11],⟨areaIndex (0,1,8),true,(218937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[2, 8, 81, 83, 85, 10],⟨areaIndex (2,3,7),true,(132881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[6, 9, 79, 2, 86, 0],⟨areaIndex (2,3,8),true,(64373/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(64373/500000)⟩, ⟨areaIndex (2,3,7),true,(132881/1000000)⟩, ⟨areaIndex (0,1,8),true,(218937/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(62173/500000)⟩, ⟨areaIndex (2,4,8),false,(575787/1000000)⟩, ⟨areaIndex (1,2,5),true,(318843/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(338989/1000000)⟩, ⟨areaIndex (3,4,7),false,(12593/20000)⟩, ⟨areaIndex (1,2,3),true,(318843/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(47199/200000)⟩, ⟨areaIndex (4,7,8),true,(152989/1000000)⟩, ⟨areaIndex (0,3,4),true,(35313/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.support 12 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [5, 73] ⟨areaIndex (1,2,4),true,(57093/200000)⟩, .regular ⟨.polynomial 0,[3, 99, 91],⟨areaIndex (0,1,3),true,(404937/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[74, 3, 87],⟨areaIndex (3,4,7),false,(157403/250000)⟩⟩, .regular ⟨.polynomial 17,[1, 92, 106, 95, 77],⟨areaIndex (0,1,4),true,(2263/20000)⟩⟩,
   .regular ⟨.polynomial 18,[91, 87, 4, 89, 8],⟨areaIndex (2,3,7),true,(16611/125000)⟩⟩, .regular ⟨.polynomial 19,[92, 85, 0, 8, 2],⟨areaIndex (2,3,8),true,(25751/200000)⟩⟩,
   .regular ⟨.polynomial 13,[15, 88, 103, 93, 66],⟨areaIndex (0,3,4),true,(56529/200000)⟩⟩, .regular ⟨.polynomial 4,[92, 97, 90, 99, 13, 98, 84],⟨areaIndex (4,7,8),true,(76503/500000)⟩⟩,
   .regular ⟨.polynomial 14,[109, 97, 95, 111, 1, 13, 82],⟨areaIndex (0,2,4),true,(236151/1000000)⟩⟩, .regular ⟨.polynomial 8,[104, 100, 4],⟨areaIndex (1,2,3),true,(39861/125000)⟩⟩,
   .regular ⟨.polynomial 15,[82, 5, 95],⟨areaIndex (3,4,7),false,(125921/200000)⟩⟩, .regular ⟨.polynomial 9,[96, 94, 3],⟨areaIndex (2,4,8),true,(169503/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(169503/500000)⟩, ⟨areaIndex (3,4,7),false,(125921/200000)⟩, ⟨areaIndex (1,2,3),true,(39861/125000)⟩,
   ⟨areaIndex (0,2,4),true,(236151/1000000)⟩, ⟨areaIndex (4,7,8),true,(76503/500000)⟩, ⟨areaIndex (0,3,4),true,(56529/200000)⟩,
   ⟨areaIndex (2,3,8),true,(25751/200000)⟩, ⟨areaIndex (2,3,7),true,(16611/125000)⟩, ⟨areaIndex (0,1,4),true,(2263/20000)⟩,
   ⟨areaIndex (3,4,7),false,(157403/250000)⟩, ⟨areaIndex (0,1,3),true,(404937/1000000)⟩, ⟨areaIndex (1,2,4),true,(57093/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 10,[2],⟨areaIndex (1,2,5),true,(39861/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[91, 103, 111, 15, 4, 12, 85],⟨areaIndex (2,4,8),false,(143931/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[92, 104, 112, 16, 7, 106],⟨areaIndex (3,4,8),true,(124363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[87, 0, 3, 9, 120, 13, 11],⟨areaIndex (0,1,8),true,(219643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[2, 8, 99, 101, 103, 10],⟨areaIndex (2,3,7),true,(16613/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[6, 9, 97, 2, 104, 0],⟨areaIndex (2,3,8),true,(128763/1000000)⟩⟩,
   .support 12 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [5, 91] ⟨areaIndex (1,2,4),true,(142753/500000)⟩, .regular ⟨.polynomial 0,[3, 117, 109],⟨areaIndex (0,1,3),true,(405643/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[92, 3, 105],⟨areaIndex (3,4,7),false,(629589/1000000)⟩⟩, .regular ⟨.polynomial 17,[1, 110, 124, 113, 95],⟨areaIndex (0,1,4),true,(113231/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[109, 105, 4, 107, 8],⟨areaIndex (2,3,7),true,(26581/200000)⟩⟩, .regular ⟨.polynomial 19,[110, 103, 0, 8, 2],⟨areaIndex (2,3,8),true,(128767/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(128767/1000000)⟩, ⟨areaIndex (2,3,7),true,(26581/200000)⟩, ⟨areaIndex (0,1,4),true,(113231/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(629589/1000000)⟩, ⟨areaIndex (0,1,3),true,(405643/1000000)⟩, ⟨areaIndex (1,2,4),true,(142753/500000)⟩,
   ⟨areaIndex (2,3,8),true,(128763/1000000)⟩, ⟨areaIndex (2,3,7),true,(16613/125000)⟩, ⟨areaIndex (0,1,8),true,(219643/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(124363/1000000)⟩, ⟨areaIndex (2,4,8),false,(143931/250000)⟩, ⟨areaIndex (1,2,5),true,(39861/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 13,[15, 106, 121, 111, 84],⟨areaIndex (0,3,4),true,(70673/250000)⟩⟩, .regular ⟨.polynomial 4,[110, 115, 108, 117, 13, 116, 102],⟨areaIndex (4,7,8),true,(9563/62500)⟩⟩,
   .regular ⟨.polynomial 14,[127, 115, 113, 129, 1, 13, 100],⟨areaIndex (0,2,4),true,(236179/1000000)⟩⟩, .regular ⟨.polynomial 8,[122, 118, 4],⟨areaIndex (1,2,3),true,(63781/200000)⟩⟩,
   .regular ⟨.polynomial 15,[100, 5, 113],⟨areaIndex (3,4,7),false,(157397/250000)⟩⟩, .regular ⟨.polynomial 9,[114, 112, 3],⟨areaIndex (2,4,8),true,(5297/15625)⟩⟩,
   .regular ⟨.polynomial 10,[2],⟨areaIndex (1,2,5),true,(63781/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[109, 121, 129, 15, 4, 12, 103],⟨areaIndex (2,4,8),false,(143929/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[110, 122, 130, 16, 7, 124],⟨areaIndex (3,4,8),true,(124369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[105, 0, 3, 9, 138, 13, 11],⟨areaIndex (0,1,8),true,(6873/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[2, 8, 117, 119, 121, 10],⟨areaIndex (2,3,7),true,(33227/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[6, 9, 115, 2, 122, 0],⟨areaIndex (2,3,8),true,(128769/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(128769/1000000)⟩, ⟨areaIndex (2,3,7),true,(33227/250000)⟩, ⟨areaIndex (0,1,8),true,(6873/31250)⟩,
   ⟨areaIndex (3,4,8),true,(124369/1000000)⟩, ⟨areaIndex (2,4,8),false,(143929/250000)⟩, ⟨areaIndex (1,2,5),true,(63781/200000)⟩,
   ⟨areaIndex (2,4,8),true,(5297/15625)⟩, ⟨areaIndex (3,4,7),false,(157397/250000)⟩, ⟨areaIndex (1,2,3),true,(63781/200000)⟩,
   ⟨areaIndex (0,2,4),true,(236179/1000000)⟩, ⟨areaIndex (4,7,8),true,(9563/62500)⟩, ⟨areaIndex (0,3,4),true,(70673/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.support 12 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [5, 109] ⟨areaIndex (1,2,4),true,(285521/1000000)⟩, .regular ⟨.polynomial 0,[3, 135, 127],⟨areaIndex (0,1,3),true,(25371/62500)⟩⟩,
   .regular ⟨.polynomial 16,[110, 3, 123],⟨areaIndex (3,4,7),false,(125917/200000)⟩⟩, .regular ⟨.polynomial 17,[1, 128, 142, 131, 113],⟨areaIndex (0,1,4),true,(7079/62500)⟩⟩,
   .regular ⟨.polynomial 13,[13, 122, 137, 127, 100],⟨areaIndex (0,3,4),true,(282701/1000000)⟩⟩, .regular ⟨.polynomial 14,[142, 130, 128, 144, 0, 10, 115],⟨areaIndex (0,2,4),true,(236187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[120, 132, 140, 8, 0, 5, 114],⟨areaIndex (2,4,8),false,(575713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[121, 133, 141, 9, 2, 135],⟨areaIndex (3,4,8),true,(12437/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[116, 0, 14, 8, 149, 6, 4],⟨areaIndex (0,1,8),true,(110029/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[2, 19, 128, 130, 132, 9],⟨areaIndex (2,3,7),true,(132909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[7, 20, 126, 2, 133, 0],⟨areaIndex (2,3,8),true,(12877/100000)⟩⟩, .regular ⟨.polynomial 0,[2, 145, 137],⟨areaIndex (0,1,3),true,(203029/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(203029/500000)⟩, ⟨areaIndex (2,3,8),true,(12877/100000)⟩, ⟨areaIndex (2,3,7),true,(132909/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(110029/500000)⟩, ⟨areaIndex (3,4,8),true,(12437/100000)⟩, ⟨areaIndex (2,4,8),false,(575713/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(236187/1000000)⟩, ⟨areaIndex (0,3,4),true,(282701/1000000)⟩, ⟨areaIndex (0,1,4),true,(7079/62500)⟩,
   ⟨areaIndex (3,4,7),false,(125917/200000)⟩, ⟨areaIndex (0,1,3),true,(25371/62500)⟩, ⟨areaIndex (1,2,4),true,(285521/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 20,[143, 139, 2],⟨areaIndex (1,2,3),true,(318909/1000000)⟩⟩, .regular ⟨.polynomial 17,[1, 138, 152, 141, 123],⟨areaIndex (0,1,4),true,(56639/500000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 132, 147, 137, 110],⟨areaIndex (0,3,4),true,(282703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[129, 141, 149, 6, 0, 143],⟨areaIndex (3,4,8),true,(124371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[124, 0, 22, 5, 157, 4, 2],⟨areaIndex (0,1,8),true,(55027/250000)⟩⟩, .regular ⟨.polynomial 0,[0, 151, 143],⟨areaIndex (0,1,3),true,(101527/250000)⟩⟩,
   .regular ⟨.polynomial 17,[0, 143, 157, 146, 128],⟨areaIndex (0,1,4),true,(113283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[127, 3, 25, 8, 160, 1, 0],⟨areaIndex (0,1,8),true,(220129/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[0, 154, 146],⟨areaIndex (0,1,3),true,(406129/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(406129/1000000)⟩, ⟨areaIndex (0,1,8),true,(220129/1000000)⟩, ⟨areaIndex (0,1,4),true,(113283/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(101527/250000)⟩, ⟨areaIndex (0,1,8),true,(55027/250000)⟩, ⟨areaIndex (3,4,8),true,(124371/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(282703/1000000)⟩, ⟨areaIndex (0,1,4),true,(56639/500000)⟩, ⟨areaIndex (1,2,3),true,(318909/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(406129/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(318909/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(3849/5000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,7),true,(132909/1000000)⟩, ⟨areaIndex (2,3,8),true,(12877/100000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(5297/15625)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state10.contains) = true := by decide +kernel
  intro e he
  exact hb11 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmmpStage1
