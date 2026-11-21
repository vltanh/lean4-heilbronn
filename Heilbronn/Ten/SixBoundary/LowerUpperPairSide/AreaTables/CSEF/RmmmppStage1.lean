module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmmmpp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmmmppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((7517/62500),(82421/125000)), ((54407/500000),(147339/500000)), ((416421/1000000),(881791/1000000)), ((744687/1000000),(907/1000)), ((54407/500000),(147339/500000)), ((744687/1000000),(487407/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((408109/1000000),(169891/200000)), ((60157/500000),(538167/1000000)), ((373847/1000000),(328761/500000)), ((36059/100000),(91149/125000)), ((619533/1000000),(1)), ((60157/500000),(747639/1000000))]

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
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) true, Bracket.fact (1,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(68362783141/125000000000)⟩, ⟨areaIndex (2,3,4),false,(862578549/1000000000)⟩, ⟨areaIndex (1,4,5),false,(147339/500000)⟩,
   ⟨areaIndex (1,3,5),false,(241858721851/250000000000)⟩, ⟨areaIndex (1,3,4),false,(445593/500000)⟩, ⟨areaIndex (0,2,3),false,(54857979307/62500000000)⟩,
   ⟨areaIndex (0,1,4),false,(147339/500000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(58280694951/500000000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(744687/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,4,5),true,(54407/500000)⟩, ⟨areaIndex (1,3,5),true,(744687/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(352661/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,4,7),true,(76101675251/500000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(8364384297/31250000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(26699348453/125000000000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (68362783141/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (862578549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (147339/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (241858721851/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (445593/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (54857979307/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (147339/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (58280694951/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (744687/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (54407/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (744687/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (352661/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (76101675251/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (8364384297/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (26699348453/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 3 2 4 7 8

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 4 7 0 2 3 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 4 7 2 3 5 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 7 8 0 2 3 4

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 7 8 2 3 4 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,3,4,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (3,4,7,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def terms14 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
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

def terms18 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation19 : Relation := .fan (2,3,5) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 1 5 0 2 3 4

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 7 8 1 2 3 5

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 7 8 1 3 4 5

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,3,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (3,5,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,2,3) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 4 8 1 2 3 5

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,3,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 31, 19],⟨areaIndex (0,3,7),false,(43233/62500)⟩⟩, .regular ⟨.polynomial 1,[2, 20, 16],⟨areaIndex (3,4,7),false,(676579/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[37, 30, 36, 32, 8],⟨areaIndex (0,3,5),true,(6901/40000)⟩⟩, .regular ⟨.polynomial 3,[24, 16, 22, 17, 3],⟨areaIndex (2,4,7),true,(33457/250000)⟩⟩,
   .regular ⟨.polynomial 4,[34, 22, 33, 25, 9],⟨areaIndex (3,4,8),true,(158613/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 23, 34, 25, 10],⟨areaIndex (3,5,8),true,(133743/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[40, 17, 34, 29, 8],⟨areaIndex (0,3,5),true,(66093/250000)⟩⟩, .regular ⟨.polynomial 7,[3, 36, 14, 40, 20, 37, 6],⟨areaIndex (2,4,8),true,(147283/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[41, 15, 26, 35, 37, 4, 6],⟨areaIndex (0,2,8),true,(88277/500000)⟩⟩, .regular ⟨.polynomial 9,[29, 16, 3, 5, 27, 17, 7],⟨areaIndex (2,5,8),true,(83583/500000)⟩⟩,
   .regular ⟨.polynomial 10,[43, 17, 40, 23, 42, 20, 11],⟨areaIndex (0,7,8),true,(126711/1000000)⟩⟩, .regular ⟨.polynomial 11,[22, 24, 27, 21, 31, 18, 12],⟨areaIndex (5,7,8),true,(102883/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(102883/1000000)⟩, ⟨areaIndex (0,7,8),true,(126711/1000000)⟩, ⟨areaIndex (2,5,8),true,(83583/500000)⟩,
   ⟨areaIndex (0,2,8),true,(88277/500000)⟩, ⟨areaIndex (2,4,8),true,(147283/1000000)⟩, ⟨areaIndex (0,3,5),true,(66093/250000)⟩,
   ⟨areaIndex (3,5,8),true,(133743/1000000)⟩, ⟨areaIndex (3,4,8),true,(158613/1000000)⟩, ⟨areaIndex (2,4,7),true,(33457/250000)⟩,
   ⟨areaIndex (0,3,5),true,(6901/40000)⟩, ⟨areaIndex (3,4,7),false,(676579/1000000)⟩, ⟨areaIndex (0,3,7),false,(43233/62500)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[13, 31, 8],⟨areaIndex (3,4,7),false,(635751/1000000)⟩⟩, .regular ⟨.polynomial 13,[8, 23, 20],⟨areaIndex (3,4,7),true,(344613/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[40],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 15,[26],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 16,[37],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[22, 35, 46, 8, 10, 37],⟨areaIndex (3,5,8),true,(81469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[23, 36, 47, 9, 46, 34, 29],⟨areaIndex (4,5,8),true,(11937/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[20, 5, 15, 38, 24, 49],⟨areaIndex (0,3,7),false,(309029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, false⟩,[21, 15, 12, 38, 53, 52],⟨areaIndex (0,2,8),true,(37517/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[5, 3, 11, 39, 22, 37],⟨areaIndex (2,4,8),false,(40643/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[22, 32, 35, 41, 55, 1],⟨areaIndex (0,2,7),true,(18739/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[23, 33, 36, 42, 43, 13],⟨areaIndex (2,5,7),true,(155059/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(155059/1000000)⟩, ⟨areaIndex (0,2,7),true,(18739/125000)⟩, ⟨areaIndex (2,4,8),false,(40643/100000)⟩,
   ⟨areaIndex (0,2,8),true,(37517/200000)⟩, ⟨areaIndex (0,3,7),false,(309029/500000)⟩, ⟨areaIndex (4,5,8),true,(11937/125000)⟩,
   ⟨areaIndex (3,5,8),true,(81469/500000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(344613/1000000)⟩, ⟨areaIndex (3,4,7),false,(635751/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[11, 31, 34, 19, 57, 56, 1],⟨areaIndex (0,2,8),true,(119409/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[12, 32, 35, 20, 45, 41, 1],⟨areaIndex (2,5,8),true,(4361/20000)⟩⟩,
   .support 17 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [11, 28] ⟨areaIndex (1,2,4),true,(249343/1000000)⟩, .regular ⟨.polynomial 18,[16, 40],⟨areaIndex (0,2,3),true,(726561/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[12, 2, 10],⟨areaIndex (2,3,8),false,(131503/250000)⟩⟩, .regular ⟨.polynomial 3,[50, 42, 48, 21, 0],⟨areaIndex (2,4,7),true,(7437/50000)⟩⟩,
   .regular ⟨.polynomial 20,[50, 43, 49, 4, 1],⟨areaIndex (2,5,7),true,(170213/1000000)⟩⟩, .regular ⟨.polynomial 21,[3, 42, 24, 52, 15],⟨areaIndex (0,3,4),true,(55357/200000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 50, 61, 53, 37],⟨areaIndex (3,4,8),true,(161513/1000000)⟩⟩, .regular ⟨.polynomial 22,[67, 53, 26, 18, 36],⟨areaIndex (0,2,5),true,(147829/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[0, 45, 62, 54, 17],⟨areaIndex (0,3,5),true,(135627/500000)⟩⟩, .regular ⟨.polynomial 24,[53, 42, 48, 2, 13],⟨areaIndex (3,7,8),true,(50399/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(50399/500000)⟩, ⟨areaIndex (0,3,5),true,(135627/500000)⟩, ⟨areaIndex (0,2,5),true,(147829/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(161513/1000000)⟩, ⟨areaIndex (0,3,4),true,(55357/200000)⟩, ⟨areaIndex (2,5,7),true,(170213/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(7437/50000)⟩, ⟨areaIndex (2,3,8),false,(131503/250000)⟩, ⟨areaIndex (0,2,3),true,(726561/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(249343/1000000)⟩, ⟨areaIndex (2,5,8),true,(4361/20000)⟩, ⟨areaIndex (0,2,8),true,(119409/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 7,[6, 65, 43, 8, 49, 4, 16],⟨areaIndex (2,4,8),true,(34671/200000)⟩⟩, .regular ⟨.polynomial 25,[9, 59, 58, 71, 5, 22, 40],⟨areaIndex (0,2,4),true,(114129/500000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 45, 6, 51, 0, 2, 39],⟨areaIndex (0,7,8),true,(2697/20000)⟩⟩, .regular ⟨.polynomial 26,[65, 27, 62, 52, 24, 3, 23],⟨areaIndex (1,7,8),true,(13901/100000)⟩⟩,
   .regular ⟨.polynomial 27,[51, 0, 62, 4, 63, 47, 44],⟨areaIndex (5,7,8),true,(4181/40000)⟩⟩, .regular ⟨.polynomial 12,[42, 60, 11],⟨areaIndex (3,4,7),false,(620839/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[61, 55, 6],⟨areaIndex (2,3,8),true,(143399/500000)⟩⟩, .regular ⟨.polynomial 29,[25, 7, 2],⟨areaIndex (3,5,7),true,(368261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[49, 1, 73, 19, 12, 65],⟨areaIndex (3,4,8),true,(40993/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[50, 2, 74, 20, 10, 65],⟨areaIndex (3,5,8),true,(10471/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[30, 2, 15, 65, 51, 11],⟨areaIndex (0,3,7),false,(595197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[31, 1, 21, 4, 31],⟨areaIndex (2,3,8),false,(260707/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(260707/500000)⟩, ⟨areaIndex (0,3,7),false,(595197/1000000)⟩, ⟨areaIndex (3,5,8),true,(10471/62500)⟩,
   ⟨areaIndex (3,4,8),true,(40993/250000)⟩, ⟨areaIndex (3,5,7),true,(368261/1000000)⟩, ⟨areaIndex (2,3,8),true,(143399/500000)⟩,
   ⟨areaIndex (3,4,7),false,(620839/1000000)⟩, ⟨areaIndex (5,7,8),true,(4181/40000)⟩, ⟨areaIndex (1,7,8),true,(13901/100000)⟩,
   ⟨areaIndex (0,7,8),true,(2697/20000)⟩, ⟨areaIndex (0,2,4),true,(114129/500000)⟩, ⟨areaIndex (2,4,8),true,(34671/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[32, 2, 22, 5, 49, 64],⟨areaIndex (2,4,8),false,(393639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[1, 13, 62, 68, 21, 24],⟨areaIndex (0,2,7),true,(86093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[2, 14, 63, 69, 70, 24],⟨areaIndex (2,5,7),true,(85857/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[9, 58, 15, 6, 23, 13, 1],⟨areaIndex (0,2,8),true,(264333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[10, 59, 16, 7, 72, 68, 1],⟨areaIndex (2,5,8),true,(225219/1000000)⟩⟩, .regular ⟨.polynomial 18,[14, 66],⟨areaIndex (0,2,3),true,(7347/10000)⟩⟩,
   .regular ⟨.polynomial 19,[38, 1, 8],⟨areaIndex (2,3,8),false,(102849/200000)⟩⟩, .regular ⟨.polynomial 3,[76, 68, 74, 18, 0],⟨areaIndex (2,4,7),true,(156859/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[76, 69, 75, 3, 1],⟨areaIndex (2,5,7),true,(35081/200000)⟩⟩, .regular ⟨.polynomial 21,[3, 68, 22, 78, 41],⟨areaIndex (0,3,4),true,(56577/200000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 15, 87, 79, 63],⟨areaIndex (3,4,8),true,(33193/200000)⟩⟩, .regular ⟨.polynomial 22,[93, 79, 24, 44, 62],⟨areaIndex (0,2,5),true,(74907/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(74907/500000)⟩, ⟨areaIndex (3,4,8),true,(33193/200000)⟩, ⟨areaIndex (0,3,4),true,(56577/200000)⟩,
   ⟨areaIndex (2,5,7),true,(35081/200000)⟩, ⟨areaIndex (2,4,7),true,(156859/1000000)⟩, ⟨areaIndex (2,3,8),false,(102849/200000)⟩,
   ⟨areaIndex (0,2,3),true,(7347/10000)⟩, ⟨areaIndex (2,5,8),true,(225219/1000000)⟩, ⟨areaIndex (0,2,8),true,(264333/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(85857/500000)⟩, ⟨areaIndex (0,2,7),true,(86093/500000)⟩, ⟨areaIndex (2,4,8),false,(393639/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 23,[0, 71, 88, 80, 43],⟨areaIndex (0,3,5),true,(135929/500000)⟩⟩, .regular ⟨.polynomial 24,[18, 68, 74, 2, 12],⟨areaIndex (3,7,8),true,(13371/125000)⟩⟩,
   .regular ⟨.polynomial 7,[6, 91, 69, 8, 75, 4, 15],⟨areaIndex (2,4,8),true,(183507/1000000)⟩⟩, .regular ⟨.polynomial 25,[9, 85, 84, 97, 5, 48, 66],⟨areaIndex (0,2,4),true,(57733/250000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 71, 6, 77, 0, 2, 65],⟨areaIndex (0,7,8),true,(138349/1000000)⟩⟩, .regular ⟨.polynomial 26,[91, 24, 88, 78, 50, 3, 49],⟨areaIndex (1,7,8),true,(141413/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[77, 0, 88, 4, 89, 73, 70],⟨areaIndex (5,7,8),true,(10553/100000)⟩⟩, .regular ⟨.polynomial 12,[68, 86, 11],⟨areaIndex (3,4,7),false,(7659/12500)⟩⟩,
   .regular ⟨.polynomial 28,[87, 81, 6],⟨areaIndex (2,3,8),true,(36621/125000)⟩⟩, .regular ⟨.polynomial 29,[23, 7, 2],⟨areaIndex (3,5,7),true,(190017/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[75, 1, 99, 18, 12, 91],⟨areaIndex (3,4,8),true,(83977/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[76, 2, 100, 19, 10, 91],⟨areaIndex (3,5,8),true,(42411/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(42411/250000)⟩, ⟨areaIndex (3,4,8),true,(83977/500000)⟩, ⟨areaIndex (3,5,7),true,(190017/500000)⟩,
   ⟨areaIndex (2,3,8),true,(36621/125000)⟩, ⟨areaIndex (3,4,7),false,(7659/12500)⟩, ⟨areaIndex (5,7,8),true,(10553/100000)⟩,
   ⟨areaIndex (1,7,8),true,(141413/1000000)⟩, ⟨areaIndex (0,7,8),true,(138349/1000000)⟩, ⟨areaIndex (0,2,4),true,(57733/250000)⟩,
   ⟨areaIndex (2,4,8),true,(183507/1000000)⟩, ⟨areaIndex (3,7,8),true,(13371/125000)⟩, ⟨areaIndex (0,3,5),true,(135929/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[73, 1, 9, 3, 73],⟨areaIndex (2,3,8),false,(255559/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[57, 3, 16, 92, 78, 12],⟨areaIndex (0,3,7),false,(59011/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[58, 2, 21, 5, 75, 90],⟨areaIndex (2,4,8),false,(192487/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[2, 13, 88, 94, 21, 23],⟨areaIndex (0,2,7),true,(90889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[3, 14, 89, 95, 96, 23],⟨areaIndex (2,5,7),true,(88239/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[9, 84, 15, 6, 23, 13, 1],⟨areaIndex (0,2,8),true,(137141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[10, 85, 16, 7, 98, 94, 1],⟨areaIndex (2,5,8),true,(228323/1000000)⟩⟩, .regular ⟨.polynomial 18,[14, 92],⟨areaIndex (0,2,3),true,(738199/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[64, 1, 8],⟨areaIndex (2,3,8),false,(509033/1000000)⟩⟩, .regular ⟨.polynomial 3,[102, 94, 100, 18, 0],⟨areaIndex (2,4,7),true,(160319/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[102, 95, 101, 3, 1],⟨areaIndex (2,5,7),true,(22221/125000)⟩⟩, .regular ⟨.polynomial 21,[3, 94, 22, 104, 67],⟨areaIndex (0,3,4),true,(141853/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(141853/500000)⟩, ⟨areaIndex (2,5,7),true,(22221/125000)⟩, ⟨areaIndex (2,4,7),true,(160319/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(509033/1000000)⟩, ⟨areaIndex (0,2,3),true,(738199/1000000)⟩, ⟨areaIndex (2,5,8),true,(228323/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(137141/500000)⟩, ⟨areaIndex (2,5,7),true,(88239/500000)⟩, ⟨areaIndex (0,2,7),true,(90889/500000)⟩,
   ⟨areaIndex (2,4,8),false,(192487/500000)⟩, ⟨areaIndex (0,3,7),false,(59011/100000)⟩, ⟨areaIndex (2,3,8),false,(255559/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 4,[0, 15, 113, 105, 89],⟨areaIndex (3,4,8),true,(42057/250000)⟩⟩, .regular ⟨.polynomial 22,[119, 105, 24, 70, 88],⟨areaIndex (0,2,5),true,(37497/250000)⟩⟩,
   .regular ⟨.polynomial 23,[0, 97, 114, 106, 69],⟨areaIndex (0,3,5),true,(271911/1000000)⟩⟩, .regular ⟨.polynomial 24,[18, 94, 100, 2, 12],⟨areaIndex (3,7,8),true,(111413/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[6, 117, 95, 8, 101, 4, 14],⟨areaIndex (2,4,8),true,(37263/200000)⟩⟩, .regular ⟨.polynomial 25,[9, 111, 110, 123, 5, 74, 92],⟨areaIndex (0,2,4),true,(231563/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 97, 6, 103, 0, 2, 91],⟨areaIndex (0,7,8),true,(140087/1000000)⟩⟩, .regular ⟨.polynomial 26,[117, 24, 114, 104, 76, 3, 75],⟨areaIndex (1,7,8),true,(14309/100000)⟩⟩,
   .regular ⟨.polynomial 27,[103, 0, 114, 4, 115, 99, 96],⟨areaIndex (5,7,8),true,(106247/1000000)⟩⟩, .regular ⟨.polynomial 12,[94, 112, 11],⟨areaIndex (3,4,7),false,(30463/50000)⟩⟩,
   .regular ⟨.polynomial 28,[113, 107, 6],⟨areaIndex (2,3,8),true,(297413/1000000)⟩⟩, .regular ⟨.polynomial 29,[23, 7, 2],⟨areaIndex (3,5,7),true,(48413/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(48413/125000)⟩, ⟨areaIndex (2,3,8),true,(297413/1000000)⟩, ⟨areaIndex (3,4,7),false,(30463/50000)⟩,
   ⟨areaIndex (5,7,8),true,(106247/1000000)⟩, ⟨areaIndex (1,7,8),true,(14309/100000)⟩, ⟨areaIndex (0,7,8),true,(140087/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(231563/1000000)⟩, ⟨areaIndex (2,4,8),true,(37263/200000)⟩, ⟨areaIndex (3,7,8),true,(111413/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(271911/1000000)⟩, ⟨areaIndex (0,2,5),true,(37497/250000)⟩, ⟨areaIndex (3,4,8),true,(42057/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[101, 1, 125, 18, 12, 117],⟨areaIndex (3,4,8),true,(33933/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[102, 2, 126, 19, 10, 117],⟨areaIndex (3,5,8),true,(171039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[99, 1, 9, 3, 99],⟨areaIndex (2,3,8),false,(506599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[83, 3, 16, 118, 104, 12],⟨areaIndex (0,3,7),false,(293909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[84, 2, 21, 5, 101, 116],⟨areaIndex (2,4,8),false,(378849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[2, 13, 114, 120, 21, 23],⟨areaIndex (0,2,7),true,(46467/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[3, 14, 115, 121, 122, 23],⟨areaIndex (2,5,7),true,(89311/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[9, 110, 15, 6, 23, 13, 1],⟨areaIndex (0,2,8),true,(139267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[10, 111, 16, 7, 124, 120, 1],⟨areaIndex (2,5,8),true,(229723/1000000)⟩⟩, .regular ⟨.polynomial 18,[14, 118],⟨areaIndex (0,2,3),true,(739937/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[111, 2, 135],⟨areaIndex (2,3,8),false,(253097/500000)⟩⟩, .regular ⟨.polynomial 3,[128, 120, 126, 18, 0],⟨areaIndex (2,4,7),true,(32347/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(32347/200000)⟩, ⟨areaIndex (2,3,8),false,(253097/500000)⟩, ⟨areaIndex (0,2,3),true,(739937/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(229723/1000000)⟩, ⟨areaIndex (0,2,8),true,(139267/500000)⟩, ⟨areaIndex (2,5,7),true,(89311/500000)⟩,
   ⟨areaIndex (0,2,7),true,(46467/250000)⟩, ⟨areaIndex (2,4,8),false,(378849/1000000)⟩, ⟨areaIndex (0,3,7),false,(293909/500000)⟩,
   ⟨areaIndex (2,3,8),false,(506599/1000000)⟩, ⟨areaIndex (3,5,8),true,(171039/1000000)⟩, ⟨areaIndex (3,4,8),true,(33933/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 20,[128, 121, 127, 3, 1],⟨areaIndex (2,5,7),true,(89511/500000)⟩⟩, .regular ⟨.polynomial 21,[3, 120, 22, 130, 93],⟨areaIndex (0,3,4),true,(11357/40000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 15, 139, 131, 115],⟨areaIndex (3,4,8),true,(169739/1000000)⟩⟩, .regular ⟨.polynomial 22,[145, 131, 24, 96, 114],⟨areaIndex (0,2,5),true,(150003/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[0, 123, 140, 132, 95],⟨areaIndex (0,3,5),true,(54383/200000)⟩⟩, .regular ⟨.polynomial 24,[18, 120, 126, 2, 12],⟨areaIndex (3,7,8),true,(28669/250000)⟩⟩,
   .regular ⟨.polynomial 7,[6, 143, 121, 8, 127, 4, 14],⟨areaIndex (2,4,8),true,(7503/40000)⟩⟩, .regular ⟨.polynomial 25,[9, 137, 136, 149, 5, 100, 118],⟨areaIndex (0,2,4),true,(231821/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 123, 6, 129, 0, 2, 117],⟨areaIndex (0,7,8),true,(17651/125000)⟩⟩, .regular ⟨.polynomial 26,[143, 24, 140, 130, 102, 3, 101],⟨areaIndex (1,7,8),true,(72157/500000)⟩⟩,
   .regular ⟨.polynomial 27,[129, 0, 140, 4, 141, 125, 122],⟨areaIndex (5,7,8),true,(106773/1000000)⟩⟩, .regular ⟨.polynomial 12,[120, 138, 11],⟨areaIndex (3,4,7),false,(151961/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(151961/250000)⟩, ⟨areaIndex (5,7,8),true,(106773/1000000)⟩, ⟨areaIndex (1,7,8),true,(72157/500000)⟩,
   ⟨areaIndex (0,7,8),true,(17651/125000)⟩, ⟨areaIndex (0,2,4),true,(231821/1000000)⟩, ⟨areaIndex (2,4,8),true,(7503/40000)⟩,
   ⟨areaIndex (3,7,8),true,(28669/250000)⟩, ⟨areaIndex (0,3,5),true,(54383/200000)⟩, ⟨areaIndex (0,2,5),true,(150003/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(169739/1000000)⟩, ⟨areaIndex (0,3,4),true,(11357/40000)⟩, ⟨areaIndex (2,5,7),true,(89511/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 28,[139, 133, 6],⟨areaIndex (2,3,8),true,(75169/250000)⟩⟩, .regular ⟨.polynomial 29,[23, 7, 2],⟨areaIndex (3,5,7),true,(49061/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[127, 1, 151, 18, 12, 143],⟨areaIndex (3,4,8),true,(85397/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[128, 2, 152, 19, 10, 143],⟨areaIndex (3,5,8),true,(172051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[125, 1, 9, 3, 125],⟨areaIndex (2,3,8),false,(50421/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[109, 3, 16, 144, 130, 12],⟨areaIndex (0,3,7),false,(146651/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[110, 2, 21, 5, 127, 142],⟨areaIndex (2,4,8),false,(93591/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[2, 13, 140, 146, 21, 23],⟨areaIndex (0,2,7),true,(187853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[3, 14, 141, 147, 148, 23],⟨areaIndex (2,5,7),true,(89863/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[9, 136, 15, 6, 23, 13, 1],⟨areaIndex (0,2,8),true,(35077/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[10, 137, 16, 7, 150, 146, 1],⟨areaIndex (2,5,8),true,(57603/250000)⟩⟩, .regular ⟨.polynomial 18,[14, 144],⟨areaIndex (0,2,3),true,(370529/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(370529/500000)⟩, ⟨areaIndex (2,5,8),true,(57603/250000)⟩, ⟨areaIndex (0,2,8),true,(35077/125000)⟩,
   ⟨areaIndex (2,5,7),true,(89863/500000)⟩, ⟨areaIndex (0,2,7),true,(187853/1000000)⟩, ⟨areaIndex (2,4,8),false,(93591/250000)⟩,
   ⟨areaIndex (0,3,7),false,(146651/250000)⟩, ⟨areaIndex (2,3,8),false,(50421/100000)⟩, ⟨areaIndex (3,5,8),true,(172051/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(85397/500000)⟩, ⟨areaIndex (3,5,7),true,(49061/125000)⟩, ⟨areaIndex (2,3,8),true,(75169/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 30,[137, 2, 161],⟨areaIndex (2,3,8),false,(31507/62500)⟩⟩, .regular ⟨.polynomial 3,[154, 146, 152, 18, 0],⟨areaIndex (2,4,7),true,(32527/200000)⟩⟩,
   .regular ⟨.polynomial 20,[154, 147, 153, 3, 1],⟨areaIndex (2,5,7),true,(179889/1000000)⟩⟩, .regular ⟨.polynomial 21,[3, 146, 22, 156, 119],⟨areaIndex (0,3,4),true,(284043/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 15, 165, 157, 141],⟨areaIndex (3,4,8),true,(34167/200000)⟩⟩, .regular ⟨.polynomial 22,[171, 157, 24, 122, 140],⟨areaIndex (0,2,5),true,(30001/200000)⟩⟩,
   .regular ⟨.polynomial 23,[0, 149, 166, 158, 121],⟨areaIndex (0,3,5),true,(67979/250000)⟩⟩, .regular ⟨.polynomial 24,[18, 146, 152, 2, 12],⟨areaIndex (3,7,8),true,(117133/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[6, 169, 147, 8, 153, 4, 14],⟨areaIndex (2,4,8),true,(188303/1000000)⟩⟩, .regular ⟨.polynomial 25,[9, 163, 162, 175, 5, 126, 144],⟨areaIndex (0,2,4),true,(115991/500000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 149, 6, 155, 0, 2, 143],⟨areaIndex (0,7,8),true,(17753/125000)⟩⟩, .regular ⟨.polynomial 26,[169, 24, 166, 156, 128, 3, 127],⟨areaIndex (1,7,8),true,(9077/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(9077/62500)⟩, ⟨areaIndex (0,7,8),true,(17753/125000)⟩, ⟨areaIndex (0,2,4),true,(115991/500000)⟩,
   ⟨areaIndex (2,4,8),true,(188303/1000000)⟩, ⟨areaIndex (3,7,8),true,(117133/1000000)⟩, ⟨areaIndex (0,3,5),true,(67979/250000)⟩,
   ⟨areaIndex (0,2,5),true,(30001/200000)⟩, ⟨areaIndex (3,4,8),true,(34167/200000)⟩, ⟨areaIndex (0,3,4),true,(284043/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(179889/1000000)⟩, ⟨areaIndex (2,4,7),true,(32527/200000)⟩, ⟨areaIndex (2,3,8),false,(31507/62500)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 27,[155, 0, 166, 4, 167, 151, 148],⟨areaIndex (5,7,8),true,(107169/1000000)⟩⟩, .regular ⟨.polynomial 12,[146, 164, 11],⟨areaIndex (3,4,7),false,(18967/31250)⟩⟩,
   .regular ⟨.polynomial 28,[165, 159, 6],⟨areaIndex (2,3,8),true,(303133/1000000)⟩⟩, .regular ⟨.polynomial 29,[23, 7, 2],⟨areaIndex (3,5,7),true,(396353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[153, 1, 177, 18, 12, 169],⟨areaIndex (3,4,8),true,(17163/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[154, 2, 178, 19, 10, 169],⟨areaIndex (3,5,8),true,(43203/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[151, 1, 9, 3, 151],⟨areaIndex (2,3,8),false,(251323/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[135, 3, 16, 170, 156, 12],⟨areaIndex (0,3,7),false,(117153/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[136, 2, 21, 5, 153, 168],⟨areaIndex (2,4,8),false,(370987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[2, 13, 166, 172, 21, 23],⟨areaIndex (0,2,7),true,(189031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[3, 14, 167, 173, 175, 13],⟨areaIndex (2,4,7),true,(40811/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[4, 15, 168, 174, 175, 24],⟨areaIndex (2,5,7),true,(180413/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(180413/1000000)⟩, ⟨areaIndex (2,4,7),true,(40811/250000)⟩, ⟨areaIndex (0,2,7),true,(189031/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(370987/1000000)⟩, ⟨areaIndex (0,3,7),false,(117153/200000)⟩, ⟨areaIndex (2,3,8),false,(251323/500000)⟩,
   ⟨areaIndex (3,5,8),true,(43203/250000)⟩, ⟨areaIndex (3,4,8),true,(17163/100000)⟩, ⟨areaIndex (3,5,7),true,(396353/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(303133/1000000)⟩, ⟨areaIndex (3,4,7),false,(18967/31250)⟩, ⟨areaIndex (5,7,8),true,(107169/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[10, 163, 16, 7, 24, 14, 2],⟨areaIndex (0,2,8),true,(56381/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[11, 164, 17, 8, 177, 173, 1],⟨areaIndex (2,5,8),true,(115431/500000)⟩⟩,
   .regular ⟨.polynomial 18,[15, 171],⟨areaIndex (0,2,3),true,(370937/500000)⟩⟩, .regular ⟨.polynomial 1,[160, 178, 4],⟨areaIndex (3,4,7),false,(121267/200000)⟩⟩,
   .regular ⟨.polynomial 20,[180, 173, 179, 2, 9],⟨areaIndex (2,5,7),true,(11281/62500)⟩⟩, .regular ⟨.polynomial 21,[2, 172, 22, 182, 145],⟨areaIndex (0,3,4),true,(284127/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 15, 191, 183, 167],⟨areaIndex (3,4,8),true,(171659/1000000)⟩⟩, .regular ⟨.polynomial 24,[16, 170, 176, 0, 10],⟨areaIndex (3,7,8),true,(59511/500000)⟩⟩,
   .regular ⟨.polynomial 7,[9, 193, 171, 5, 177, 2, 12],⟨areaIndex (2,4,8),true,(47203/250000)⟩⟩, .regular ⟨.polynomial 25,[6, 187, 186, 199, 3, 150, 168],⟨areaIndex (0,2,4),true,(116049/500000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 173, 4, 179, 0, 2, 167],⟨areaIndex (0,7,8),true,(28529/200000)⟩⟩, .regular ⟨.polynomial 26,[193, 22, 190, 180, 152, 3, 151],⟨areaIndex (1,7,8),true,(29187/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(29187/200000)⟩, ⟨areaIndex (0,7,8),true,(28529/200000)⟩, ⟨areaIndex (0,2,4),true,(116049/500000)⟩,
   ⟨areaIndex (2,4,8),true,(47203/250000)⟩, ⟨areaIndex (3,7,8),true,(59511/500000)⟩, ⟨areaIndex (3,4,8),true,(171659/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(284127/1000000)⟩, ⟨areaIndex (2,5,7),true,(11281/62500)⟩, ⟨areaIndex (3,4,7),false,(121267/200000)⟩,
   ⟨areaIndex (0,2,3),true,(370937/500000)⟩, ⟨areaIndex (2,5,8),true,(115431/500000)⟩, ⟨areaIndex (0,2,8),true,(56381/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 27,[179, 0, 190, 4, 191, 175, 172],⟨areaIndex (5,7,8),true,(107473/1000000)⟩⟩, .regular ⟨.polynomial 28,[188, 182, 5],⟨areaIndex (2,3,8),true,(152511/500000)⟩⟩,
   .regular ⟨.polynomial 29,[20, 6, 1],⟨areaIndex (3,5,7),true,(399307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[176, 1, 200, 14, 9, 192],⟨areaIndex (3,4,8),true,(17227/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[177, 2, 201, 15, 33, 192],⟨areaIndex (3,5,8),true,(86699/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[174, 1, 8, 3, 174],⟨areaIndex (2,3,8),false,(501497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[158, 3, 13, 193, 179, 35],⟨areaIndex (0,3,7),false,(292589/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[159, 2, 17, 5, 176, 191],⟨areaIndex (2,4,8),false,(368391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[2, 12, 189, 195, 17, 19],⟨areaIndex (0,2,7),true,(94927/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[3, 13, 190, 196, 198, 12],⟨areaIndex (2,4,7),true,(2558/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[4, 14, 191, 197, 198, 20],⟨areaIndex (2,5,7),true,(18091/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[19, 186, 15, 7, 20, 13, 2],⟨areaIndex (0,2,8),true,(56563/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(56563/200000)⟩, ⟨areaIndex (2,5,7),true,(18091/100000)⟩, ⟨areaIndex (2,4,7),true,(2558/15625)⟩,
   ⟨areaIndex (0,2,7),true,(94927/500000)⟩, ⟨areaIndex (2,4,8),false,(368391/1000000)⟩, ⟨areaIndex (0,3,7),false,(292589/500000)⟩,
   ⟨areaIndex (2,3,8),false,(501497/1000000)⟩, ⟨areaIndex (3,5,8),true,(86699/500000)⟩, ⟨areaIndex (3,4,8),true,(17227/100000)⟩,
   ⟨areaIndex (3,5,7),true,(399307/1000000)⟩, ⟨areaIndex (2,3,8),true,(152511/500000)⟩, ⟨areaIndex (5,7,8),true,(107473/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[20, 187, 16, 8, 200, 196, 1],⟨areaIndex (2,5,8),true,(115593/500000)⟩⟩, .regular ⟨.polynomial 18,[14, 194],⟨areaIndex (0,2,3),true,(148499/200000)⟩⟩,
   .regular ⟨.polynomial 1,[183, 201, 4],⟨areaIndex (3,4,7),false,(605867/1000000)⟩⟩, .regular ⟨.polynomial 20,[203, 196, 202, 2, 9],⟨areaIndex (2,5,7),true,(18097/100000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 195, 45, 205, 168],⟨areaIndex (0,3,4),true,(284191/1000000)⟩⟩, .regular ⟨.polynomial 4,[0, 15, 214, 206, 190],⟨areaIndex (3,4,8),true,(172293/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[16, 193, 199, 0, 10],⟨areaIndex (3,7,8),true,(120497/1000000)⟩⟩, .regular ⟨.polynomial 7,[9, 216, 194, 5, 200, 2, 12],⟨areaIndex (2,4,8),true,(37837/200000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 210, 209, 222, 3, 173, 191],⟨areaIndex (0,2,4),true,(116093/500000)⟩⟩, .regular ⟨.polynomial 10,[7, 196, 4, 202, 0, 2, 190],⟨areaIndex (0,7,8),true,(17891/125000)⟩⟩,
   .regular ⟨.polynomial 26,[216, 21, 213, 203, 175, 3, 174],⟨areaIndex (1,7,8),true,(73241/500000)⟩⟩, .regular ⟨.polynomial 27,[202, 0, 213, 4, 214, 198, 195],⟨areaIndex (5,7,8),true,(10771/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(10771/100000)⟩, ⟨areaIndex (1,7,8),true,(73241/500000)⟩, ⟨areaIndex (0,7,8),true,(17891/125000)⟩,
   ⟨areaIndex (0,2,4),true,(116093/500000)⟩, ⟨areaIndex (2,4,8),true,(37837/200000)⟩, ⟨areaIndex (3,7,8),true,(120497/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(172293/1000000)⟩, ⟨areaIndex (0,3,4),true,(284191/1000000)⟩, ⟨areaIndex (2,5,7),true,(18097/100000)⟩,
   ⟨areaIndex (3,4,7),false,(605867/1000000)⟩, ⟨areaIndex (0,2,3),true,(148499/200000)⟩, ⟨areaIndex (2,5,8),true,(115593/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 28,[211, 205, 5],⟨areaIndex (2,3,8),true,(306497/1000000)⟩⟩, .regular ⟨.polynomial 29,[20, 6, 1],⟨areaIndex (3,5,7),true,(80321/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[199, 1, 223, 14, 9, 215],⟨areaIndex (3,4,8),true,(17277/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[200, 2, 224, 15, 56, 215],⟨areaIndex (3,5,8),true,(86927/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[197, 1, 8, 3, 197],⟨areaIndex (2,3,8),false,(31289/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[181, 3, 13, 216, 202, 58],⟨areaIndex (0,3,7),false,(584719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[182, 2, 17, 5, 199, 214],⟨areaIndex (2,4,8),false,(73273/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[2, 12, 212, 218, 17, 19],⟨areaIndex (0,2,7),true,(190469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[3, 13, 213, 219, 221, 12],⟨areaIndex (2,4,7),true,(164067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[4, 14, 214, 220, 221, 20],⟨areaIndex (2,5,7),true,(90643/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[19, 209, 15, 7, 20, 13, 2],⟨areaIndex (0,2,8),true,(283501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[20, 210, 16, 8, 223, 219, 1],⟨areaIndex (2,5,8),true,(46287/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(46287/200000)⟩, ⟨areaIndex (0,2,8),true,(283501/1000000)⟩, ⟨areaIndex (2,5,7),true,(90643/500000)⟩,
   ⟨areaIndex (2,4,7),true,(164067/1000000)⟩, ⟨areaIndex (0,2,7),true,(190469/1000000)⟩, ⟨areaIndex (2,4,8),false,(73273/200000)⟩,
   ⟨areaIndex (0,3,7),false,(584719/1000000)⟩, ⟨areaIndex (2,3,8),false,(31289/62500)⟩, ⟨areaIndex (3,5,8),true,(86927/500000)⟩,
   ⟨areaIndex (3,4,8),true,(17277/100000)⟩, ⟨areaIndex (3,5,7),true,(80321/200000)⟩, ⟨areaIndex (2,3,8),true,(306497/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 18,[14, 217],⟨areaIndex (0,2,3),true,(371489/500000)⟩⟩, .regular ⟨.polynomial 1,[206, 224, 4],⟨areaIndex (3,4,7),false,(75689/125000)⟩⟩,
   .regular ⟨.polynomial 20,[226, 219, 225, 2, 9],⟨areaIndex (2,5,7),true,(45333/250000)⟩⟩, .regular ⟨.polynomial 21,[2, 218, 68, 228, 191],⟨areaIndex (0,3,4),true,(284241/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 15, 237, 229, 213],⟨areaIndex (3,4,8),true,(43197/250000)⟩⟩, .regular ⟨.polynomial 24,[16, 216, 222, 0, 10],⟨areaIndex (3,7,8),true,(1901/15625)⟩⟩,
   .regular ⟨.polynomial 7,[9, 239, 217, 5, 223, 2, 12],⟨areaIndex (2,4,8),true,(94737/500000)⟩⟩, .regular ⟨.polynomial 25,[6, 233, 232, 245, 3, 196, 214],⟨areaIndex (0,2,4),true,(46451/200000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 219, 4, 225, 0, 2, 213],⟨areaIndex (0,7,8),true,(143509/1000000)⟩⟩, .regular ⟨.polynomial 26,[239, 21, 236, 226, 198, 3, 197],⟨areaIndex (1,7,8),true,(73457/500000)⟩⟩,
   .regular ⟨.polynomial 27,[225, 0, 236, 4, 237, 221, 218],⟨areaIndex (5,7,8),true,(53949/500000)⟩⟩, .regular ⟨.polynomial 28,[234, 228, 5],⟨areaIndex (2,3,8),true,(19229/62500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(19229/62500)⟩, ⟨areaIndex (5,7,8),true,(53949/500000)⟩, ⟨areaIndex (1,7,8),true,(73457/500000)⟩,
   ⟨areaIndex (0,7,8),true,(143509/1000000)⟩, ⟨areaIndex (0,2,4),true,(46451/200000)⟩, ⟨areaIndex (2,4,8),true,(94737/500000)⟩,
   ⟨areaIndex (3,7,8),true,(1901/15625)⟩, ⟨areaIndex (3,4,8),true,(43197/250000)⟩, ⟨areaIndex (0,3,4),true,(284241/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(45333/250000)⟩, ⟨areaIndex (3,4,7),false,(75689/125000)⟩, ⟨areaIndex (0,2,3),true,(371489/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 29,[20, 6, 1],⟨areaIndex (3,5,7),true,(50427/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[222, 1, 246, 14, 9, 238],⟨areaIndex (3,4,8),true,(86583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[223, 2, 247, 15, 79, 238],⟨areaIndex (3,5,8),true,(21777/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[220, 1, 8, 3, 220],⟨areaIndex (2,3,8),false,(499939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[204, 3, 13, 239, 225, 81],⟨areaIndex (0,3,7),false,(584369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[205, 2, 17, 5, 222, 237],⟨areaIndex (2,4,8),false,(364761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[2, 12, 235, 241, 17, 19],⟨areaIndex (0,2,7),true,(47737/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[3, 13, 236, 242, 244, 12],⟨areaIndex (2,4,7),true,(82173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[18, 231, 14, 6, 19, 12, 1],⟨areaIndex (0,2,8),true,(284033/1000000)⟩⟩, .regular ⟨.polynomial 18,[12, 238],⟨areaIndex (0,2,3),true,(743359/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[0, 237, 87, 247, 210],⟨areaIndex (0,3,4),true,(7107/25000)⟩⟩, .regular ⟨.polynomial 4,[0, 11, 256, 248, 232],⟨areaIndex (3,4,8),true,(173179/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(173179/1000000)⟩, ⟨areaIndex (0,3,4),true,(7107/25000)⟩, ⟨areaIndex (0,2,3),true,(743359/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(284033/1000000)⟩, ⟨areaIndex (2,4,7),true,(82173/500000)⟩, ⟨areaIndex (0,2,7),true,(47737/250000)⟩,
   ⟨areaIndex (2,4,8),false,(364761/1000000)⟩, ⟨areaIndex (0,3,7),false,(584369/1000000)⟩, ⟨areaIndex (2,3,8),false,(499939/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(21777/125000)⟩, ⟨areaIndex (3,4,8),true,(86583/500000)⟩, ⟨areaIndex (3,5,7),true,(50427/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 24,[12, 235, 241, 0, 6],⟨areaIndex (3,7,8),true,(30649/250000)⟩⟩, .regular ⟨.polynomial 7,[5, 258, 236, 3, 242, 2, 8],⟨areaIndex (2,4,8),true,(189699/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 252, 251, 264, 3, 215, 233],⟨areaIndex (0,2,4),true,(232309/1000000)⟩⟩, .regular ⟨.polynomial 31,[257, 212, 254, 1, 216, 3, 215],⟨areaIndex (1,4,8),true,(238397/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 239, 5, 245, 1, 3, 233],⟨areaIndex (0,7,8),true,(143813/1000000)⟩⟩, .regular ⟨.polynomial 32,[262, 0, 4],⟨areaIndex (0,3,7),true,(359409/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[253, 247, 5],⟨areaIndex (2,3,8),true,(77149/250000)⟩⟩, .regular ⟨.polynomial 13,[7, 6, 242],⟨areaIndex (3,4,7),true,(15551/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[241, 1, 265, 11, 9, 257],⟨areaIndex (3,4,8),true,(173481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[238, 1, 13, 256, 221, 248],⟨areaIndex (3,5,7),false,(5011/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[239, 1, 8, 3, 239],⟨areaIndex (2,3,8),false,(499399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[240, 2, 9, 4, 223, 250],⟨areaIndex (3,5,8),false,(87443/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(87443/250000)⟩, ⟨areaIndex (2,3,8),false,(499399/1000000)⟩, ⟨areaIndex (3,5,7),false,(5011/8000)⟩,
   ⟨areaIndex (3,4,8),true,(173481/1000000)⟩, ⟨areaIndex (3,4,7),true,(15551/40000)⟩, ⟨areaIndex (2,3,8),true,(77149/250000)⟩,
   ⟨areaIndex (0,3,7),true,(359409/1000000)⟩, ⟨areaIndex (0,7,8),true,(143813/1000000)⟩, ⟨areaIndex (1,4,8),true,(238397/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(232309/1000000)⟩, ⟨areaIndex (2,4,8),true,(189699/1000000)⟩, ⟨areaIndex (3,7,8),true,(30649/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[1, 11, 253, 259, 213, 264, 8],⟨areaIndex (1,4,7),true,(82009/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[2, 12, 254, 260, 262, 11],⟨areaIndex (2,4,7),true,(32913/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(32913/200000)⟩, ⟨areaIndex (1,4,7),true,(82009/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(743359/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(359409/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(82009/250000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(77149/250000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(32913/200000)⟩, ⟨areaIndex (2,4,8),true,(189699/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(15551/40000)⟩, ⟨areaIndex (3,5,7),false,(5011/8000)⟩, ⟨areaIndex (3,5,8),false,(87443/250000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state20.contains) = true := by decide +kernel
  intro e he
  exact hb21 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmmmppStage1
