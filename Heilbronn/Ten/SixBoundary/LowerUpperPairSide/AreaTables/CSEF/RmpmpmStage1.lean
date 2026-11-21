module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmpmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(666111/1000000)), ((105659/1000000),(58437/200000)), ((440739/1000000),(881867/1000000)), ((606037/1000000),(907/1000)), ((105659/1000000),(58437/200000)), ((152231/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((357989/1000000),(440929/500000)), ((30383/200000),(654233/1000000)), ((137719/500000),(156807/200000)), ((429909/1000000),(870881/1000000)), ((323483/500000),(1)), ((119813/1000000),(595039/1000000))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(652910888173/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(959011273/1000000000)⟩, ⟨areaIndex (2,3,4),false,(2697433/3125000)⟩,
   ⟨areaIndex (1,4,5),false,(58437/200000)⟩, ⟨areaIndex (1,3,9),false,(704013608767/1000000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787187/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(105659/1000000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(105659/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(121616092381/200000000000)⟩, ⟨areaIndex (1,3,4),true,(141563/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(105659/1000000)⟩, ⟨areaIndex (0,1,3),true,(85592576467/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (652910888173/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (959011273/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (2697433/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (58437/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (704013608767/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787187/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (121616092381/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (141563/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (85592576467/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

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

def relation12 : Relation := .fan (0,8,9) 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .fan (1,2,3) 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .fan (2,3,5) 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (3,4,7) 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 3 5 2 4 7 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 4 8 1 2 3 5

def clause19 : Clause := [(relation19.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19]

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
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 21, 18],⟨areaIndex (3,4,7),false,(677179/1000000)⟩⟩, .regular ⟨.polynomial 1,[24, 17, 22, 18, 1],⟨areaIndex (2,4,7),true,(112099/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[25, 15, 22, 16, 3],⟨areaIndex (3,4,8),true,(23589/250000)⟩⟩, .regular ⟨.polynomial 3,[26, 11, 1, 0, 2],⟨areaIndex (2,4,8),true,(110929/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[26, 12, 17, 2, 24, 14, 3],⟨areaIndex (2,5,8),true,(149021/1000000)⟩⟩, .regular ⟨.polynomial 5,[19, 21, 24, 17, 27, 13, 7],⟨areaIndex (5,7,8),true,(6011/62500)⟩⟩,
   .regular ⟨.polynomial 6,[8, 27, 4],⟨areaIndex (3,4,7),false,(4113/6250)⟩⟩, .regular ⟨.polynomial 7,[4, 19, 15],⟨areaIndex (3,4,7),true,(70089/250000)⟩⟩,
   .regular ⟨.polynomial 8,[38],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 9,[23],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[16, 21, 42, 44, 48, 40, 39],⟨areaIndex (1,2,7),true,(57487/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[15, 22, 35, 37, 46, 44, 42],⟨areaIndex (0,7,8),true,(11757/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(11757/100000)⟩, ⟨areaIndex (1,2,7),true,(57487/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(70089/250000)⟩, ⟨areaIndex (3,4,7),false,(4113/6250)⟩,
   ⟨areaIndex (5,7,8),true,(6011/62500)⟩, ⟨areaIndex (2,5,8),true,(149021/1000000)⟩, ⟨areaIndex (2,4,8),true,(110929/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(23589/250000)⟩, ⟨areaIndex (2,4,7),true,(112099/1000000)⟩, ⟨areaIndex (3,4,7),false,(677179/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[14, 4, 10, 33, 2, 26],⟨areaIndex (3,5,7),false,(681469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[15, 10, 9, 33, 51, 50, 49],⟨areaIndex (0,1,8),true,(107139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[4, 27, 9, 34, 37, 28],⟨areaIndex (3,4,8),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[15, 27, 31, 36, 53, 52, 1],⟨areaIndex (0,1,7),true,(2123/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[16, 28, 32, 37, 39, 12],⟨areaIndex (2,4,7),true,(114653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[17, 29, 33, 38, 39, 12],⟨areaIndex (2,5,7),true,(120079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[11, 26, 30, 3, 55, 54, 2],⟨areaIndex (0,1,8),true,(114993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[12, 27, 31, 4, 42, 2],⟨areaIndex (2,4,8),true,(115457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[13, 28, 32, 5, 42, 39, 2],⟨areaIndex (2,5,8),true,(190989/1000000)⟩⟩, .support 10 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [12, 24] ⟨areaIndex (1,2,4),true,(124797/500000)⟩,
   .regular ⟨.polynomial 11,[38, 16],⟨areaIndex (2,3,5),true,(348013/500000)⟩⟩, .regular ⟨.polynomial 12,[11, 55, 30],⟨areaIndex (0,8,9),true,(30357/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(30357/100000)⟩, ⟨areaIndex (2,3,5),true,(348013/500000)⟩, ⟨areaIndex (1,2,4),true,(124797/500000)⟩,
   ⟨areaIndex (2,5,8),true,(190989/1000000)⟩, ⟨areaIndex (2,4,8),true,(115457/1000000)⟩, ⟨areaIndex (0,1,8),true,(114993/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(120079/1000000)⟩, ⟨areaIndex (2,4,7),true,(114653/1000000)⟩, ⟨areaIndex (0,1,7),true,(2123/20000)⟩,
   ⟨areaIndex (3,4,8),true,(99767/1000000)⟩, ⟨areaIndex (0,1,8),true,(107139/1000000)⟩, ⟨areaIndex (3,5,7),false,(681469/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 13,[13, 50, 45],⟨areaIndex (1,2,3),true,(150487/500000)⟩⟩, .regular ⟨.polynomial 14,[15, 4, 38],⟨areaIndex (2,3,8),false,(623011/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[11, 38, 34],⟨areaIndex (3,4,7),true,(285767/1000000)⟩⟩, .regular ⟨.polynomial 1,[50, 43, 48, 7, 1],⟨areaIndex (2,4,7),true,(120831/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 44, 49, 7, 2],⟨areaIndex (2,5,7),true,(132409/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 43, 54, 52, 34],⟨areaIndex (2,4,5),true,(13493/125000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 43, 38, 7, 46, 44, 17],⟨areaIndex (2,4,8),true,(15521/125000)⟩⟩, .regular ⟨.polynomial 5,[45, 47, 1, 43, 8, 39, 33],⟨areaIndex (5,7,8),true,(302/3125)⟩⟩,
   .regular ⟨.polynomial 6,[34, 53, 4],⟨areaIndex (3,4,7),false,(162337/250000)⟩⟩, .regular ⟨.polynomial 8,[8],⟨areaIndex (1,2,5),true,(150487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[40, 45, 66, 68, 72, 9, 63],⟨areaIndex (1,2,7),true,(11757/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[39, 46, 59, 61, 16, 68, 11],⟨areaIndex (0,7,8),true,(123721/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(123721/1000000)⟩, ⟨areaIndex (1,2,7),true,(11757/100000)⟩, ⟨areaIndex (1,2,5),true,(150487/500000)⟩,
   ⟨areaIndex (3,4,7),false,(162337/250000)⟩, ⟨areaIndex (5,7,8),true,(302/3125)⟩, ⟨areaIndex (2,4,8),true,(15521/125000)⟩,
   ⟨areaIndex (2,4,5),true,(13493/125000)⟩, ⟨areaIndex (2,5,7),true,(132409/1000000)⟩, ⟨areaIndex (2,4,7),true,(120831/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(285767/1000000)⟩, ⟨areaIndex (2,3,8),false,(623011/1000000)⟩, ⟨areaIndex (1,2,3),true,(150487/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[38, 9, 8, 57, 26, 50],⟨areaIndex (3,5,7),false,(336147/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[11, 49, 53, 58, 75, 74, 18],⟨areaIndex (0,1,7),true,(53977/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[5, 46, 50, 23, 75, 74, 0],⟨areaIndex (0,1,8),true,(28849/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[6, 47, 51, 24, 16, 9, 10],⟨areaIndex (2,5,8),true,(24491/125000)⟩⟩,
   .support 10 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [6, 43] ⟨areaIndex (1,2,4),true,(67313/250000)⟩, .regular ⟨.polynomial 11,[57, 9],⟨areaIndex (2,3,5),true,(69649/100000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 74, 49],⟨areaIndex (0,8,9),true,(309721/1000000)⟩⟩, .regular ⟨.polynomial 13,[8, 69, 64],⟨areaIndex (1,2,3),true,(30357/100000)⟩⟩,
   .regular ⟨.polynomial 14,[34, 4, 57],⟨areaIndex (2,3,8),false,(77259/125000)⟩⟩, .regular ⟨.polynomial 1,[68, 61, 66, 14, 0],⟨areaIndex (2,4,7),true,(30777/250000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 62, 67, 6, 1],⟨areaIndex (2,5,7),true,(3357/25000)⟩⟩, .regular ⟨.polynomial 17,[6, 61, 72, 70, 52],⟨areaIndex (2,4,5),true,(109989/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(109989/1000000)⟩, ⟨areaIndex (2,5,7),true,(3357/25000)⟩, ⟨areaIndex (2,4,7),true,(30777/250000)⟩,
   ⟨areaIndex (2,3,8),false,(77259/125000)⟩, ⟨areaIndex (1,2,3),true,(30357/100000)⟩, ⟨areaIndex (0,8,9),true,(309721/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(69649/100000)⟩, ⟨areaIndex (1,2,4),true,(67313/250000)⟩, ⟨areaIndex (2,5,8),true,(24491/125000)⟩,
   ⟨areaIndex (0,1,8),true,(28849/250000)⟩, ⟨areaIndex (0,1,7),true,(53977/500000)⟩, ⟨areaIndex (3,5,7),false,(336147/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 18,[2, 61, 56, 6, 64, 62, 11],⟨areaIndex (2,4,8),true,(126241/1000000)⟩⟩, .regular ⟨.polynomial 5,[63, 65, 1, 61, 7, 57, 51],⟨areaIndex (5,7,8),true,(96911/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[52, 71, 4],⟨areaIndex (3,4,7),false,(647071/1000000)⟩⟩, .regular ⟨.polynomial 8,[7],⟨areaIndex (1,2,5),true,(30357/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[58, 63, 84, 86, 90, 8, 81],⟨areaIndex (1,2,7),true,(117877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[57, 64, 77, 79, 14, 86, 10],⟨areaIndex (0,7,8),true,(124587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[56, 27, 8, 75, 44, 68],⟨areaIndex (3,5,7),false,(669901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[10, 67, 71, 76, 93, 92, 16],⟨areaIndex (0,1,7),true,(54067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[5, 64, 68, 41, 93, 92, 0],⟨areaIndex (0,1,8),true,(57729/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[6, 65, 69, 42, 15, 9, 10],⟨areaIndex (2,5,8),true,(49507/250000)⟩⟩,
   .support 10 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [6, 61] ⟨areaIndex (1,2,4),true,(135787/500000)⟩, .regular ⟨.polynomial 11,[75, 9],⟨areaIndex (2,3,5),true,(696761/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(696761/1000000)⟩, ⟨areaIndex (1,2,4),true,(135787/500000)⟩, ⟨areaIndex (2,5,8),true,(49507/250000)⟩,
   ⟨areaIndex (0,1,8),true,(57729/500000)⟩, ⟨areaIndex (0,1,7),true,(54067/500000)⟩, ⟨areaIndex (3,5,7),false,(669901/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(124587/1000000)⟩, ⟨areaIndex (1,2,7),true,(117877/1000000)⟩, ⟨areaIndex (1,2,5),true,(30357/100000)⟩,
   ⟨areaIndex (3,4,7),false,(647071/1000000)⟩, ⟨areaIndex (5,7,8),true,(96911/1000000)⟩, ⟨areaIndex (2,4,8),true,(126241/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 12,[6, 92, 67],⟨areaIndex (0,8,9),true,(310587/1000000)⟩⟩, .regular ⟨.polynomial 13,[8, 87, 82],⟨areaIndex (1,2,3),true,(303877/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[52, 4, 75],⟨areaIndex (2,3,8),false,(153993/250000)⟩⟩, .regular ⟨.polynomial 1,[86, 79, 84, 14, 0],⟨areaIndex (2,4,7),true,(387/3125)⟩⟩,
   .regular ⟨.polynomial 16,[4, 80, 85, 6, 1],⟨areaIndex (2,5,7),true,(16887/125000)⟩⟩, .regular ⟨.polynomial 17,[6, 79, 90, 88, 70],⟨areaIndex (2,4,5),true,(11023/100000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 79, 74, 6, 82, 80, 11],⟨areaIndex (2,4,8),true,(7927/62500)⟩⟩, .regular ⟨.polynomial 5,[81, 83, 1, 79, 7, 75, 69],⟨areaIndex (5,7,8),true,(48483/500000)⟩⟩,
   .regular ⟨.polynomial 6,[70, 89, 4],⟨areaIndex (3,4,7),false,(646339/1000000)⟩⟩, .regular ⟨.polynomial 8,[7],⟨areaIndex (1,2,5),true,(303877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[76, 81, 102, 104, 108, 8, 99],⟨areaIndex (1,2,7),true,(117913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[75, 82, 95, 97, 14, 104, 10],⟨areaIndex (0,7,8),true,(124709/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(124709/1000000)⟩, ⟨areaIndex (1,2,7),true,(117913/1000000)⟩, ⟨areaIndex (1,2,5),true,(303877/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(646339/1000000)⟩, ⟨areaIndex (5,7,8),true,(48483/500000)⟩, ⟨areaIndex (2,4,8),true,(7927/62500)⟩,
   ⟨areaIndex (2,4,5),true,(11023/100000)⟩, ⟨areaIndex (2,5,7),true,(16887/125000)⟩, ⟨areaIndex (2,4,7),true,(387/3125)⟩,
   ⟨areaIndex (2,3,8),false,(153993/250000)⟩, ⟨areaIndex (1,2,3),true,(303877/1000000)⟩, ⟨areaIndex (0,8,9),true,(310587/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[74, 45, 8, 93, 62, 86],⟨areaIndex (3,5,7),false,(167283/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[10, 85, 89, 94, 111, 110, 16],⟨areaIndex (0,1,7),true,(21639/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[5, 82, 86, 59, 111, 110, 0],⟨areaIndex (0,1,8),true,(57739/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[6, 83, 87, 60, 15, 9, 10],⟨areaIndex (2,5,8),true,(99231/500000)⟩⟩,
   .support 10 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [6, 79] ⟨areaIndex (1,2,4),true,(271849/1000000)⟩, .regular ⟨.polynomial 11,[93, 9],⟨areaIndex (2,3,5),true,(43551/62500)⟩⟩,
   .regular ⟨.polynomial 12,[6, 110, 85],⟨areaIndex (0,8,9),true,(310709/1000000)⟩⟩, .regular ⟨.polynomial 13,[8, 105, 100],⟨areaIndex (1,2,3),true,(303913/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[70, 4, 93],⟨areaIndex (2,3,8),false,(307769/500000)⟩⟩, .regular ⟨.polynomial 1,[104, 97, 102, 14, 0],⟨areaIndex (2,4,7),true,(124017/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 98, 103, 6, 1],⟨areaIndex (2,5,7),true,(27053/200000)⟩⟩, .regular ⟨.polynomial 17,[6, 97, 108, 106, 88],⟨areaIndex (2,4,5),true,(110259/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(110259/1000000)⟩, ⟨areaIndex (2,5,7),true,(27053/200000)⟩, ⟨areaIndex (2,4,7),true,(124017/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(307769/500000)⟩, ⟨areaIndex (1,2,3),true,(303913/1000000)⟩, ⟨areaIndex (0,8,9),true,(310709/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(43551/62500)⟩, ⟨areaIndex (1,2,4),true,(271849/1000000)⟩, ⟨areaIndex (2,5,8),true,(99231/500000)⟩,
   ⟨areaIndex (0,1,8),true,(57739/500000)⟩, ⟨areaIndex (0,1,7),true,(21639/200000)⟩, ⟨areaIndex (3,5,7),false,(167283/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 18,[2, 97, 92, 6, 100, 98, 11],⟨areaIndex (2,4,8),true,(12701/100000)⟩⟩, .regular ⟨.polynomial 5,[99, 101, 1, 97, 7, 93, 87],⟨areaIndex (5,7,8),true,(3879/40000)⟩⟩,
   .regular ⟨.polynomial 6,[88, 107, 4],⟨areaIndex (3,4,7),false,(323081/500000)⟩⟩, .regular ⟨.polynomial 8,[7],⟨areaIndex (1,2,5),true,(303913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[94, 99, 120, 122, 126, 8, 117],⟨areaIndex (1,2,7),true,(117917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[93, 100, 113, 115, 14, 122, 10],⟨areaIndex (0,7,8),true,(15591/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[92, 63, 8, 111, 80, 104],⟨areaIndex (3,5,7),false,(334473/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[10, 103, 107, 112, 129, 128, 16],⟨areaIndex (0,1,7),true,(6763/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[5, 100, 104, 77, 129, 128, 0],⟨areaIndex (0,1,8),true,(115483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[6, 101, 105, 78, 15, 9, 10],⟨areaIndex (2,5,8),true,(198541/1000000)⟩⟩,
   .support 10 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [6, 97] ⟨areaIndex (1,2,4),true,(271881/1000000)⟩, .regular ⟨.polynomial 11,[111, 9],⟨areaIndex (2,3,5),true,(27873/40000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(27873/40000)⟩, ⟨areaIndex (1,2,4),true,(271881/1000000)⟩, ⟨areaIndex (2,5,8),true,(198541/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(115483/1000000)⟩, ⟨areaIndex (0,1,7),true,(6763/62500)⟩, ⟨areaIndex (3,5,7),false,(334473/500000)⟩,
   ⟨areaIndex (0,7,8),true,(15591/125000)⟩, ⟨areaIndex (1,2,7),true,(117917/1000000)⟩, ⟨areaIndex (1,2,5),true,(303913/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(323081/500000)⟩, ⟨areaIndex (5,7,8),true,(3879/40000)⟩, ⟨areaIndex (2,4,8),true,(12701/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 12,[6, 128, 103],⟨areaIndex (0,8,9),true,(38841/125000)⟩⟩, .regular ⟨.polynomial 13,[8, 123, 118],⟨areaIndex (1,2,3),true,(303917/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[88, 4, 111],⟨areaIndex (2,3,8),false,(615459/1000000)⟩⟩, .regular ⟨.polynomial 1,[122, 115, 120, 14, 0],⟨areaIndex (2,4,7),true,(6203/50000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 116, 121, 6, 1],⟨areaIndex (2,5,7),true,(27059/200000)⟩⟩, .regular ⟨.polynomial 17,[6, 115, 126, 124, 106],⟨areaIndex (2,4,5),true,(55131/500000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 115, 110, 6, 118, 116, 11],⟨areaIndex (2,4,8),true,(31763/250000)⟩⟩, .regular ⟨.polynomial 5,[117, 119, 1, 115, 7, 111, 105],⟨areaIndex (5,7,8),true,(6061/62500)⟩⟩,
   .regular ⟨.polynomial 6,[106, 125, 4],⟨areaIndex (3,4,7),false,(646119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[111, 116, 137, 139, 143, 7, 134],⟨areaIndex (1,2,7),true,(58959/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[110, 117, 130, 132, 13, 139, 9],⟨areaIndex (0,7,8),true,(124731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[109, 80, 7, 128, 97, 121],⟨areaIndex (3,5,7),false,(668901/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(668901/1000000)⟩, ⟨areaIndex (0,7,8),true,(124731/1000000)⟩, ⟨areaIndex (1,2,7),true,(58959/500000)⟩,
   ⟨areaIndex (3,4,7),false,(646119/1000000)⟩, ⟨areaIndex (5,7,8),true,(6061/62500)⟩, ⟨areaIndex (2,4,8),true,(31763/250000)⟩,
   ⟨areaIndex (2,4,5),true,(55131/500000)⟩, ⟨areaIndex (2,5,7),true,(27059/200000)⟩, ⟨areaIndex (2,4,7),true,(6203/50000)⟩,
   ⟨areaIndex (2,3,8),false,(615459/1000000)⟩, ⟨areaIndex (1,2,3),true,(303917/1000000)⟩, ⟨areaIndex (0,8,9),true,(38841/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[9, 120, 124, 129, 146, 145, 15],⟨areaIndex (0,1,7),true,(108211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[4, 117, 121, 94, 146, 145, 0],⟨areaIndex (0,1,8),true,(28871/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[5, 118, 122, 95, 14, 8, 9],⟨areaIndex (2,5,8),true,(39711/200000)⟩⟩, .regular ⟨.polynomial 11,[127, 7],⟨areaIndex (2,3,5),true,(348413/500000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 144, 119],⟨areaIndex (0,8,9),true,(310731/1000000)⟩⟩, .regular ⟨.polynomial 13,[7, 139, 134],⟨areaIndex (1,2,3),true,(151959/500000)⟩⟩,
   .regular ⟨.polynomial 14,[104, 3, 127],⟨areaIndex (2,3,8),false,(123089/200000)⟩⟩, .regular ⟨.polynomial 1,[138, 131, 136, 12, 0],⟨areaIndex (2,4,7),true,(124069/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 132, 137, 5, 1],⟨areaIndex (2,5,7),true,(135301/1000000)⟩⟩, .regular ⟨.polynomial 18,[1, 130, 125, 5, 133, 131, 9],⟨areaIndex (2,4,8),true,(63531/500000)⟩⟩,
   .regular ⟨.polynomial 6,[120, 139, 2],⟨areaIndex (3,4,7),false,(64611/100000)⟩⟩, .regular ⟨.polynomial 8,[5],⟨areaIndex (1,2,5),true,(151959/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(151959/500000)⟩, ⟨areaIndex (3,4,7),false,(64611/100000)⟩, ⟨areaIndex (2,4,8),true,(63531/500000)⟩,
   ⟨areaIndex (2,5,7),true,(135301/1000000)⟩, ⟨areaIndex (2,4,7),true,(124069/1000000)⟩, ⟨areaIndex (2,3,8),false,(123089/200000)⟩,
   ⟨areaIndex (1,2,3),true,(151959/500000)⟩, ⟨areaIndex (0,8,9),true,(310731/1000000)⟩, ⟨areaIndex (2,3,5),true,(348413/500000)⟩,
   ⟨areaIndex (2,5,8),true,(39711/200000)⟩, ⟨areaIndex (0,1,8),true,(28871/250000)⟩, ⟨areaIndex (0,1,7),true,(108211/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 9,[8],⟨areaIndex (3,4,5),false,(151587/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[125, 132, 145, 147, 11, 154, 8],⟨areaIndex (0,7,8),true,(31183/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[124, 95, 6, 143, 112, 136],⟨areaIndex (3,5,7),false,(167223/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[4, 131, 135, 108, 11, 21, 6],⟨areaIndex (2,5,8),true,(198557/1000000)⟩⟩,
   .support 10 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [4, 127] ⟨areaIndex (1,2,4),true,(54377/200000)⟩, .regular ⟨.polynomial 12,[3, 157, 132],⟨areaIndex (0,8,9),true,(77683/250000)⟩⟩,
   .regular ⟨.polynomial 14,[116, 2, 139],⟨areaIndex (2,3,8),false,(615443/1000000)⟩⟩, .regular ⟨.polynomial 1,[150, 143, 148, 9, 0],⟨areaIndex (2,4,7),true,(124071/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[0, 141, 136, 16, 144, 142, 5],⟨areaIndex (2,4,8),true,(15883/125000)⟩⟩, .regular ⟨.polynomial 19,[15, 138, 156, 0, 9, 114, 119],⟨areaIndex (1,4,8),true,(7489/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[132, 103, 2, 151, 120, 144],⟨areaIndex (3,5,7),false,(668889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[4, 143, 147, 152, 6, 159, 1],⟨areaIndex (1,4,7),true,(63139/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(63139/250000)⟩, ⟨areaIndex (3,5,7),false,(668889/1000000)⟩, ⟨areaIndex (1,4,8),true,(7489/50000)⟩,
   ⟨areaIndex (2,4,8),true,(15883/125000)⟩, ⟨areaIndex (2,4,7),true,(124071/1000000)⟩, ⟨areaIndex (2,3,8),false,(615443/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(77683/250000)⟩, ⟨areaIndex (1,2,4),true,(54377/200000)⟩, ⟨areaIndex (2,5,8),true,(198557/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(167223/250000)⟩, ⟨areaIndex (0,7,8),true,(31183/250000)⟩, ⟨areaIndex (3,4,5),false,(151587/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 18,[4, 145, 140, 20, 148, 146, 1],⟨areaIndex (2,4,8),true,(25413/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(25413/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(77683/250000)⟩, ⟨areaIndex (1,4,7),true,(63139/250000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(25413/200000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (3,4,5),false,(151587/500000)⟩,
   ⟨areaIndex (3,4,7),true,(285767/1000000)⟩, ⟨areaIndex (3,4,8),true,(99767/1000000)⟩]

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
  have hsub : exported.all (state11.contains) = true := by decide +kernel
  intro e he
  exact hb12 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmpmStage1
