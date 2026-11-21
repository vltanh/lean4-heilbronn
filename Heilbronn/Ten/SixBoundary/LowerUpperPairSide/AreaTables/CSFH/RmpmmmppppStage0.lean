module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmpppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(201211/500000)), ((206651/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(33041/40000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(881851/1000000)), ((119863/1000000),(661531/1000000)), ((21133/200000),(773427/1000000)), ((264237/1000000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(374243/500000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(480781457/500000000)⟩, ⟨areaIndex (2,3,4),false,(865697549/1000000000)⟩, ⟨areaIndex (1,4,5),false,(33041/40000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,1,3),false,(198962623/250000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (480781457/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (865697549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (33041/40000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82874830239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (198962623/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .six 4 8 1 2 3 5

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .affine (2,4,5,8)

def clause5 : Clause := [(relation5.index facts true).getD []]

def terms6 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause6 : Clause := [(terms6.index facts).getD []]

theorem clause6_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause6).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms6 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms6,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms7 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause7 : Clause := [(terms7.index facts).getD []]

theorem clause7_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause7).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms7 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms7,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms10 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms11 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation12 : Relation := .fan (0,1,4) 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .fan (1,4,5) 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .fan (2,3,4) 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (2,4,5) 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (3,5,7) 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 7 0 1 3 4

def clause17 : Clause := [(relation17.index facts false).getD []]

def terms18 : SignedPoly := [((1),[(0,1,4),(0,3,4)]), ((-1156/625),[(0,1,4)]), ((1156/625),[(0,1,3)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 3) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   clause6_holds S hbox hs,
   clause7_holds S hbox hs,
   clause8_holds S hs,
   clause9_holds S hs,
   clause10_holds S hs,
   clause11_holds S hs,
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   clause18_holds S hs,
   clause19_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 21, 17],⟨areaIndex (3,5,7),false,(775563/1000000)⟩⟩, .regular ⟨.polynomial 1,[39, 29, 36, 31, 8],⟨areaIndex (1,2,5),true,(1616/15625)⟩⟩,
   .regular ⟨.polynomial 2,[24, 21, 23, 22, 3],⟨areaIndex (2,5,7),true,(104527/1000000)⟩⟩, .regular ⟨.polynomial 3,[25, 11, 0, 14, 2],⟨areaIndex (2,5,8),true,(95753/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[34, 13, 26, 29, 2, 18, 7],⟨areaIndex (2,4,8),true,(101101/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 1, 14],⟨areaIndex (2,4,5),true,(144927/500000)⟩⟩,
   .regular ⟨.polynomial 6,[42],⟨areaIndex (1,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 7,[25],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 8,[38],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 9,[24],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 9,[32],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 10,[5],⟨areaIndex (2,3,4),false,(355073/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(355073/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (1,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,4,5),true,(144927/500000)⟩, ⟨areaIndex (2,4,8),true,(101101/1000000)⟩, ⟨areaIndex (2,5,8),true,(95753/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(104527/1000000)⟩, ⟨areaIndex (1,2,5),true,(1616/15625)⟩, ⟨areaIndex (3,5,7),false,(775563/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[18, 28, 43, 46, 45, 35, 25],⟨areaIndex (3,4,7),true,(2857/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[17, 34, 40, 42, 38, 8, 27],⟨areaIndex (4,7,8),true,(18817/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[16, 23, 38, 39, 43, 33, 11],⟨areaIndex (2,7,8),true,(94297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[17, 24, 39, 40, 42, 2, 27],⟨areaIndex (3,7,8),true,(119553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[4, 3, 35, 37, 54, 53, 52],⟨areaIndex (0,1,7),true,(63803/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 4, 36, 38, 8, 45, 43],⟨areaIndex (1,5,7),true,(321831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 5, 37, 39, 40, 12],⟨areaIndex (2,5,7),true,(32211/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 6, 38, 40, 9, 34],⟨areaIndex (3,5,7),false,(328631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 7, 39, 41, 12, 9],⟨areaIndex (4,5,7),false,(572231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 29, 5, 32, 49, 3],⟨areaIndex (1,5,8),true,(131293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 30, 6, 33, 44, 3],⟨areaIndex (2,5,8),true,(116429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 31, 9, 32, 59, 58, 6],⟨areaIndex (0,1,8),true,(128853/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(128853/1000000)⟩, ⟨areaIndex (2,5,8),true,(116429/1000000)⟩, ⟨areaIndex (1,5,8),true,(131293/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(572231/1000000)⟩, ⟨areaIndex (3,5,7),false,(328631/500000)⟩, ⟨areaIndex (2,5,7),true,(32211/250000)⟩,
   ⟨areaIndex (1,5,7),true,(321831/1000000)⟩, ⟨areaIndex (0,1,7),true,(63803/500000)⟩, ⟨areaIndex (3,7,8),true,(119553/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(94297/1000000)⟩, ⟨areaIndex (4,7,8),true,(18817/200000)⟩, ⟨areaIndex (3,4,7),true,(2857/20000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 11,[9, 32],⟨areaIndex (2,3,5),true,(694147/1000000)⟩⟩, .regular ⟨.polynomial 12,[1, 57, 50],⟨areaIndex (0,1,4),true,(314853/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[51, 4, 35],⟨areaIndex (1,4,5),true,(317293/1000000)⟩⟩, .regular ⟨.polynomial 14,[48, 46, 14],⟨areaIndex (2,3,4),true,(6577/20000)⟩⟩,
   .regular ⟨.polynomial 15,[23, 5, 37],⟨areaIndex (2,4,5),true,(31053/100000)⟩⟩, .regular ⟨.polynomial 16,[40, 13, 37],⟨areaIndex (3,5,7),true,(305553/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 49, 51, 1, 18],⟨areaIndex (2,5,7),true,(131571/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 39, 0, 42, 11],⟨areaIndex (2,5,8),true,(23367/200000)⟩⟩,
   .regular ⟨.polynomial 17,[69, 51, 65, 61, 6, 53, 25],⟨areaIndex (0,2,7),true,(1542/15625)⟩⟩, .regular ⟨.polynomial 4,[63, 42, 8, 58, 24, 47, 36],⟨areaIndex (2,4,8),true,(23521/200000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 2, 43],⟨areaIndex (2,4,5),true,(4093/12500)⟩⟩, .regular ⟨.polynomial 6,[9],⟨areaIndex (1,3,4),false,(685147/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(685147/1000000)⟩, ⟨areaIndex (2,4,5),true,(4093/12500)⟩, ⟨areaIndex (2,4,8),true,(23521/200000)⟩,
   ⟨areaIndex (0,2,7),true,(1542/15625)⟩, ⟨areaIndex (2,5,8),true,(23367/200000)⟩, ⟨areaIndex (2,5,7),true,(131571/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(305553/1000000)⟩, ⟨areaIndex (2,4,5),true,(31053/100000)⟩, ⟨areaIndex (2,3,4),true,(6577/20000)⟩,
   ⟨areaIndex (1,4,5),true,(317293/1000000)⟩, ⟨areaIndex (0,1,4),true,(314853/1000000)⟩, ⟨areaIndex (2,3,5),true,(694147/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 9,[11],⟨areaIndex (3,4,5),false,(305853/1000000)⟩⟩, .regular ⟨.polynomial 10,[9],⟨areaIndex (2,4,5),false,(13423/20000)⟩⟩,
   .regular ⟨.polynomial 10,[3],⟨areaIndex (2,3,4),false,(8407/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[45, 55, 70, 6, 72, 11, 52],⟨areaIndex (3,4,7),true,(14953/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[44, 61, 67, 69, 65, 6, 54],⟨areaIndex (4,7,8),true,(96297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[43, 50, 19, 66, 70, 60, 10],⟨areaIndex (2,7,8),true,(48671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[44, 51, 20, 67, 69, 2, 12],⟨areaIndex (3,7,8),true,(25183/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[4, 3, 62, 64, 81, 80, 17],⟨areaIndex (0,1,7),true,(134497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 4, 63, 65, 35, 72, 17],⟨areaIndex (1,5,7),true,(4119/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 5, 64, 66, 20, 10],⟨areaIndex (2,5,7),true,(70631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 6, 65, 67, 36, 61],⟨areaIndex (3,5,7),false,(128661/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 7, 66, 68, 9, 10],⟨areaIndex (4,5,7),false,(527833/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(527833/1000000)⟩, ⟨areaIndex (3,5,7),false,(128661/200000)⟩, ⟨areaIndex (2,5,7),true,(70631/500000)⟩,
   ⟨areaIndex (1,5,7),true,(4119/12500)⟩, ⟨areaIndex (0,1,7),true,(134497/1000000)⟩, ⟨areaIndex (3,7,8),true,(25183/200000)⟩,
   ⟨areaIndex (2,7,8),true,(48671/500000)⟩, ⟨areaIndex (4,7,8),true,(96297/1000000)⟩, ⟨areaIndex (3,4,7),true,(14953/100000)⟩,
   ⟨areaIndex (2,3,4),false,(8407/12500)⟩, ⟨areaIndex (2,4,5),false,(13423/20000)⟩, ⟨areaIndex (3,4,5),false,(305853/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 56, 5, 59, 76, 3],⟨areaIndex (1,5,8),true,(135253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 57, 6, 60, 24, 3],⟨areaIndex (2,5,8),true,(120771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 58, 9, 59, 24, 85, 6],⟨areaIndex (0,1,8),true,(697/5000)⟩⟩, .support 18 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [25, 56] ⟨areaIndex (0,1,3),true,(173777/1000000)⟩,
   .regular ⟨.polynomial 11,[10, 60],⟨areaIndex (2,3,5),true,(87149/125000)⟩⟩, .regular ⟨.polynomial 12,[2, 85, 78],⟨areaIndex (0,1,4),true,(1627/5000)⟩⟩,
   .regular ⟨.polynomial 13,[79, 5, 63],⟨areaIndex (1,4,5),true,(321253/1000000)⟩⟩, .regular ⟨.polynomial 14,[76, 74, 15],⟨areaIndex (2,3,4),true,(33553/100000)⟩⟩,
   .regular ⟨.polynomial 15,[22, 6, 65],⟨areaIndex (2,4,5),true,(20711/62500)⟩⟩, .regular ⟨.polynomial 16,[68, 14, 65],⟨areaIndex (3,5,7),true,(62383/200000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 77, 79, 1, 19],⟨areaIndex (2,5,7),true,(142227/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 67, 0, 70, 12],⟨areaIndex (2,5,8),true,(121351/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(121351/1000000)⟩, ⟨areaIndex (2,5,7),true,(142227/1000000)⟩, ⟨areaIndex (3,5,7),true,(62383/200000)⟩,
   ⟨areaIndex (2,4,5),true,(20711/62500)⟩, ⟨areaIndex (2,3,4),true,(33553/100000)⟩, ⟨areaIndex (1,4,5),true,(321253/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(1627/5000)⟩, ⟨areaIndex (2,3,5),true,(87149/125000)⟩, ⟨areaIndex (0,1,3),true,(173777/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(697/5000)⟩, ⟨areaIndex (2,5,8),true,(120771/1000000)⟩, ⟨areaIndex (1,5,8),true,(135253/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 17,[8, 79, 93, 89, 6, 81, 24],⟨areaIndex (0,2,7),true,(105627/1000000)⟩⟩, .regular ⟨.polynomial 4,[91, 70, 8, 86, 52, 75, 64],⟨areaIndex (2,4,8),true,(117891/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 2, 71],⟨areaIndex (2,4,5),true,(166121/500000)⟩⟩, .regular ⟨.polynomial 19,[11],⟨areaIndex (0,3,4),false,(826223/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[10],⟨areaIndex (1,3,4),false,(3373/5000)⟩⟩, .regular ⟨.polynomial 9,[12],⟨areaIndex (3,4,5),false,(37851/125000)⟩⟩,
   .regular ⟨.polynomial 10,[10],⟨areaIndex (2,4,5),false,(66447/100000)⟩⟩, .regular ⟨.polynomial 10,[4],⟨areaIndex (2,3,4),false,(333879/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[74, 84, 99, 7, 101, 12, 81],⟨areaIndex (3,4,7),true,(6017/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[73, 90, 96, 98, 94, 7, 83],⟨areaIndex (4,7,8),true,(19267/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[72, 79, 21, 95, 99, 89, 11],⟨areaIndex (2,7,8),true,(49271/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[73, 80, 22, 96, 98, 2, 13],⟨areaIndex (3,7,8),true,(127049/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(127049/1000000)⟩, ⟨areaIndex (2,7,8),true,(49271/500000)⟩, ⟨areaIndex (4,7,8),true,(19267/200000)⟩,
   ⟨areaIndex (3,4,7),true,(6017/40000)⟩, ⟨areaIndex (2,3,4),false,(333879/500000)⟩, ⟨areaIndex (2,4,5),false,(66447/100000)⟩,
   ⟨areaIndex (3,4,5),false,(37851/125000)⟩, ⟨areaIndex (1,3,4),false,(3373/5000)⟩, ⟨areaIndex (0,3,4),false,(826223/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(166121/500000)⟩, ⟨areaIndex (2,4,8),true,(117891/1000000)⟩, ⟨areaIndex (0,2,7),true,(105627/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[4, 3, 91, 93, 110, 20, 18],⟨areaIndex (0,1,7),true,(17077/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 4, 92, 94, 64, 101, 18],⟨areaIndex (1,5,7),true,(66087/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 5, 93, 95, 21, 11],⟨areaIndex (2,5,7),true,(143371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 6, 94, 96, 65, 90],⟨areaIndex (3,5,7),false,(641409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 7, 95, 97, 9, 10],⟨areaIndex (4,5,7),false,(521559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 85, 5, 88, 105, 3],⟨areaIndex (1,5,8),true,(27157/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 86, 6, 89, 25, 3],⟨areaIndex (2,5,8),true,(39/320)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 87, 9, 88, 25, 114, 6],⟨areaIndex (0,1,8),true,(17777/125000)⟩⟩,
   .support 18 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [26, 16] ⟨areaIndex (0,1,3),true,(90021/500000)⟩, .regular ⟨.polynomial 11,[10, 89],⟨areaIndex (2,3,5),true,(87299/125000)⟩⟩,
   .regular ⟨.polynomial 12,[2, 114, 107],⟨areaIndex (0,1,4),true,(41027/125000)⟩⟩, .regular ⟨.polynomial 13,[108, 5, 92],⟨areaIndex (1,4,5),true,(64357/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(64357/200000)⟩, ⟨areaIndex (0,1,4),true,(41027/125000)⟩, ⟨areaIndex (2,3,5),true,(87299/125000)⟩,
   ⟨areaIndex (0,1,3),true,(90021/500000)⟩, ⟨areaIndex (0,1,8),true,(17777/125000)⟩, ⟨areaIndex (2,5,8),true,(39/320)⟩,
   ⟨areaIndex (1,5,8),true,(27157/200000)⟩, ⟨areaIndex (4,5,7),false,(521559/1000000)⟩, ⟨areaIndex (3,5,7),false,(641409/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(143371/1000000)⟩, ⟨areaIndex (1,5,7),true,(66087/200000)⟩, ⟨areaIndex (0,1,7),true,(17077/125000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 14,[105, 103, 15],⟨areaIndex (2,3,4),true,(13457/40000)⟩⟩, .regular ⟨.polynomial 15,[23, 6, 94],⟨areaIndex (2,4,5),true,(166383/500000)⟩⟩,
   .regular ⟨.polynomial 16,[97, 14, 94],⟨areaIndex (3,5,7),true,(313049/1000000)⟩⟩, .regular ⟨.polynomial 2,[5, 106, 108, 1, 19],⟨areaIndex (2,5,7),true,(143611/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 96, 0, 99, 12],⟨areaIndex (2,5,8),true,(30521/250000)⟩⟩, .regular ⟨.polynomial 17,[8, 108, 122, 118, 6, 110, 24],⟨areaIndex (0,2,7),true,(10853/100000)⟩⟩,
   .regular ⟨.polynomial 4,[120, 99, 8, 115, 81, 104, 93],⟨areaIndex (2,4,8),true,(29501/250000)⟩⟩, .regular ⟨.polynomial 5,[0, 2, 100],⟨areaIndex (2,4,5),true,(10409/31250)⟩⟩,
   .regular ⟨.polynomial 19,[11],⟨areaIndex (0,3,4),false,(409979/500000)⟩⟩, .regular ⟨.polynomial 6,[10],⟨areaIndex (1,3,4),false,(83973/125000)⟩⟩,
   .regular ⟨.polynomial 9,[12],⟨areaIndex (3,4,5),false,(37701/125000)⟩⟩, .regular ⟨.polynomial 10,[10],⟨areaIndex (2,4,5),false,(26543/40000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(26543/40000)⟩, ⟨areaIndex (3,4,5),false,(37701/125000)⟩, ⟨areaIndex (1,3,4),false,(83973/125000)⟩,
   ⟨areaIndex (0,3,4),false,(409979/500000)⟩, ⟨areaIndex (2,4,5),true,(10409/31250)⟩, ⟨areaIndex (2,4,8),true,(29501/250000)⟩,
   ⟨areaIndex (0,2,7),true,(10853/100000)⟩, ⟨areaIndex (2,5,8),true,(30521/250000)⟩, ⟨areaIndex (2,5,7),true,(143611/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(313049/1000000)⟩, ⟨areaIndex (2,4,5),true,(166383/500000)⟩, ⟨areaIndex (2,3,4),true,(13457/40000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 10,[4],⟨areaIndex (2,3,4),false,(20841/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[103, 113, 128, 7, 130, 12, 110],⟨areaIndex (3,4,7),true,(30109/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[102, 119, 125, 127, 123, 7, 112],⟨areaIndex (4,7,8),true,(1927/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[101, 108, 21, 124, 128, 118, 11],⟨areaIndex (2,7,8),true,(49349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[102, 109, 22, 125, 127, 2, 13],⟨areaIndex (3,7,8),true,(63617/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[4, 3, 120, 122, 139, 20, 18],⟨areaIndex (0,1,7),true,(68969/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 4, 121, 123, 93, 130, 18],⟨areaIndex (1,5,7),true,(165287/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 5, 122, 124, 21, 11],⟨areaIndex (2,5,7),true,(71919/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 6, 123, 125, 94, 119],⟨areaIndex (3,5,7),false,(40067/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 7, 124, 126, 9, 10],⟨areaIndex (4,5,7),false,(104113/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 114, 5, 117, 134, 3],⟨areaIndex (1,5,8),true,(135877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 115, 6, 118, 25, 3],⟨areaIndex (2,5,8),true,(122181/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(122181/1000000)⟩, ⟨areaIndex (1,5,8),true,(135877/1000000)⟩, ⟨areaIndex (4,5,7),false,(104113/200000)⟩,
   ⟨areaIndex (3,5,7),false,(40067/62500)⟩, ⟨areaIndex (2,5,7),true,(71919/500000)⟩, ⟨areaIndex (1,5,7),true,(165287/500000)⟩,
   ⟨areaIndex (0,1,7),true,(68969/500000)⟩, ⟨areaIndex (3,7,8),true,(63617/500000)⟩, ⟨areaIndex (2,7,8),true,(49349/500000)⟩,
   ⟨areaIndex (4,7,8),true,(1927/20000)⟩, ⟨areaIndex (3,4,7),true,(30109/200000)⟩, ⟨areaIndex (2,3,4),false,(20841/31250)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 116, 9, 117, 25, 143, 6],⟨areaIndex (0,1,8),true,(2861/20000)⟩⟩, .support 18 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [26, 16] ⟨areaIndex (0,1,3),true,(22839/125000)⟩,
   .regular ⟨.polynomial 11,[10, 118],⟨areaIndex (2,3,5),true,(174637/250000)⟩⟩, .regular ⟨.polynomial 12,[2, 143, 136],⟨areaIndex (0,1,4),true,(6581/20000)⟩⟩,
   .regular ⟨.polynomial 13,[137, 5, 121],⟨areaIndex (1,4,5),true,(321877/1000000)⟩⟩, .regular ⟨.polynomial 14,[134, 132, 15],⟨areaIndex (2,3,4),true,(67309/200000)⟩⟩,
   .regular ⟨.polynomial 15,[23, 6, 123],⟨areaIndex (2,4,5),true,(66637/200000)⟩⟩, .regular ⟨.polynomial 16,[126, 14, 123],⟨areaIndex (3,5,7),true,(156617/500000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 135, 137, 1, 19],⟨areaIndex (2,5,7),true,(143873/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 125, 0, 128, 12],⟨areaIndex (2,5,8),true,(122209/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 137, 151, 147, 6, 139, 24],⟨areaIndex (0,2,7),true,(10947/100000)⟩⟩, .regular ⟨.polynomial 4,[149, 128, 8, 144, 110, 133, 122],⟨areaIndex (2,4,8),true,(118019/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(118019/1000000)⟩, ⟨areaIndex (0,2,7),true,(10947/100000)⟩, ⟨areaIndex (2,5,8),true,(122209/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(143873/1000000)⟩, ⟨areaIndex (3,5,7),true,(156617/500000)⟩, ⟨areaIndex (2,4,5),true,(66637/200000)⟩,
   ⟨areaIndex (2,3,4),true,(67309/200000)⟩, ⟨areaIndex (1,4,5),true,(321877/1000000)⟩, ⟨areaIndex (0,1,4),true,(6581/20000)⟩,
   ⟨areaIndex (2,3,5),true,(174637/250000)⟩, ⟨areaIndex (0,1,3),true,(22839/125000)⟩, ⟨areaIndex (0,1,8),true,(2861/20000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 5,[0, 2, 129],⟨areaIndex (2,4,5),true,(83307/250000)⟩⟩, .regular ⟨.polynomial 19,[11],⟨areaIndex (0,3,4),false,(102161/125000)⟩⟩,
   .regular ⟨.polynomial 6,[10],⟨areaIndex (1,3,4),false,(13419/20000)⟩⟩, .regular ⟨.polynomial 9,[12],⟨areaIndex (3,4,5),false,(75363/250000)⟩⟩,
   .regular ⟨.polynomial 10,[10],⟨areaIndex (2,4,5),false,(132691/200000)⟩⟩, .regular ⟨.polynomial 10,[4],⟨areaIndex (2,3,4),false,(166693/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[132, 142, 157, 7, 159, 12, 139],⟨areaIndex (3,4,7),true,(150561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[131, 148, 154, 156, 152, 7, 141],⟨areaIndex (4,7,8),true,(3011/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[130, 137, 21, 153, 157, 147, 11],⟨areaIndex (2,7,8),true,(98727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[131, 138, 22, 154, 156, 2, 13],⟨areaIndex (3,7,8),true,(3977/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[4, 3, 149, 151, 168, 20, 18],⟨areaIndex (0,1,7),true,(34609/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 4, 150, 152, 122, 159, 18],⟨areaIndex (1,5,7),true,(165299/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(165299/500000)⟩, ⟨areaIndex (0,1,7),true,(34609/250000)⟩, ⟨areaIndex (3,7,8),true,(3977/31250)⟩,
   ⟨areaIndex (2,7,8),true,(98727/1000000)⟩, ⟨areaIndex (4,7,8),true,(3011/31250)⟩, ⟨areaIndex (3,4,7),true,(150561/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(166693/250000)⟩, ⟨areaIndex (2,4,5),false,(132691/200000)⟩, ⟨areaIndex (3,4,5),false,(75363/250000)⟩,
   ⟨areaIndex (1,3,4),false,(13419/20000)⟩, ⟨areaIndex (0,3,4),false,(102161/125000)⟩, ⟨areaIndex (2,4,5),true,(83307/250000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 5, 151, 153, 21, 11],⟨areaIndex (2,5,7),true,(14391/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 6, 152, 154, 123, 148],⟨areaIndex (3,5,7),false,(80127/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 7, 153, 155, 9, 10],⟨areaIndex (4,5,7),false,(520427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 143, 5, 146, 163, 3],⟨areaIndex (1,5,8),true,(33973/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 144, 6, 147, 25, 3],⟨areaIndex (2,5,8),true,(4889/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 145, 9, 146, 25, 172, 6],⟨areaIndex (0,1,8),true,(143301/1000000)⟩⟩,
   .support 18 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [26, 16] ⟨areaIndex (0,1,3),true,(183651/1000000)⟩, .regular ⟨.polynomial 11,[10, 147],⟨areaIndex (2,3,5),true,(698577/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[2, 172, 165],⟨areaIndex (0,1,4),true,(329301/1000000)⟩⟩, .regular ⟨.polynomial 13,[166, 5, 150],⟨areaIndex (1,4,5),true,(80473/250000)⟩⟩,
   .regular ⟨.polynomial 14,[163, 161, 15],⟨areaIndex (2,3,4),true,(336561/1000000)⟩⟩, .regular ⟨.polynomial 15,[23, 6, 152],⟨areaIndex (2,4,5),true,(83311/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(83311/250000)⟩, ⟨areaIndex (2,3,4),true,(336561/1000000)⟩, ⟨areaIndex (1,4,5),true,(80473/250000)⟩,
   ⟨areaIndex (0,1,4),true,(329301/1000000)⟩, ⟨areaIndex (2,3,5),true,(698577/1000000)⟩, ⟨areaIndex (0,1,3),true,(183651/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(143301/1000000)⟩, ⟨areaIndex (2,5,8),true,(4889/40000)⟩, ⟨areaIndex (1,5,8),true,(33973/250000)⟩,
   ⟨areaIndex (4,5,7),false,(520427/1000000)⟩, ⟨areaIndex (3,5,7),false,(80127/125000)⟩, ⟨areaIndex (2,5,7),true,(14391/100000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 16,[155, 14, 152],⟨areaIndex (3,5,7),true,(19579/62500)⟩⟩, .regular ⟨.polynomial 2,[5, 164, 166, 1, 19],⟨areaIndex (2,5,7),true,(35979/250000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 154, 0, 157, 12],⟨areaIndex (2,5,8),true,(12223/100000)⟩⟩, .regular ⟨.polynomial 17,[8, 166, 180, 176, 6, 168, 24],⟨areaIndex (0,2,7),true,(27443/250000)⟩⟩,
   .regular ⟨.polynomial 4,[178, 157, 8, 173, 139, 162, 151],⟨areaIndex (2,4,8),true,(118021/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 2, 158],⟨areaIndex (2,4,5),true,(333251/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[11],⟨areaIndex (0,3,4),false,(816349/1000000)⟩⟩, .regular ⟨.polynomial 9,[11],⟨areaIndex (3,4,5),false,(301423/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[9],⟨areaIndex (2,4,5),false,(663439/1000000)⟩⟩, .regular ⟨.polynomial 10,[3],⟨areaIndex (2,3,4),false,(666749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[160, 170, 185, 6, 187, 11, 167],⟨areaIndex (3,4,7),true,(150563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[157, 164, 19, 180, 184, 174, 9],⟨areaIndex (2,7,8),true,(24683/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(24683/250000)⟩, ⟨areaIndex (3,4,7),true,(150563/1000000)⟩, ⟨areaIndex (2,3,4),false,(666749/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(663439/1000000)⟩, ⟨areaIndex (3,4,5),false,(301423/1000000)⟩, ⟨areaIndex (0,3,4),false,(816349/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(333251/1000000)⟩, ⟨areaIndex (2,4,8),true,(118021/1000000)⟩, ⟨areaIndex (0,2,7),true,(27443/250000)⟩,
   ⟨areaIndex (2,5,8),true,(12223/100000)⟩, ⟨areaIndex (2,5,7),true,(35979/250000)⟩, ⟨areaIndex (3,5,7),true,(19579/62500)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[158, 165, 20, 181, 183, 1, 11],⟨areaIndex (3,7,8),true,(31817/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[3, 2, 176, 178, 195, 18, 16],⟨areaIndex (0,1,7),true,(34651/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[4, 3, 177, 179, 149, 186, 16],⟨areaIndex (1,5,7),true,(165301/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 4, 178, 180, 19, 9],⟨areaIndex (2,5,7),true,(71961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 5, 179, 181, 150, 175],⟨areaIndex (3,5,7),false,(641007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 6, 180, 182, 8, 9],⟨areaIndex (4,5,7),false,(260203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 170, 5, 173, 190, 3],⟨areaIndex (1,5,8),true,(27179/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 171, 6, 174, 23, 3],⟨areaIndex (2,5,8),true,(122233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 172, 36, 173, 23, 199, 6],⟨areaIndex (0,1,8),true,(71689/500000)⟩⟩, .support 18 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [24, 14] ⟨areaIndex (0,1,3),true,(183959/1000000)⟩,
   .regular ⟨.polynomial 11,[10, 174],⟨areaIndex (2,3,5),true,(349291/500000)⟩⟩, .regular ⟨.polynomial 12,[2, 199, 192],⟨areaIndex (0,1,4),true,(164689/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(164689/500000)⟩, ⟨areaIndex (2,3,5),true,(349291/500000)⟩, ⟨areaIndex (0,1,3),true,(183959/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(71689/500000)⟩, ⟨areaIndex (2,5,8),true,(122233/1000000)⟩, ⟨areaIndex (1,5,8),true,(27179/200000)⟩,
   ⟨areaIndex (4,5,7),false,(260203/500000)⟩, ⟨areaIndex (3,5,7),false,(641007/1000000)⟩, ⟨areaIndex (2,5,7),true,(71961/500000)⟩,
   ⟨areaIndex (1,5,7),true,(165301/500000)⟩, ⟨areaIndex (0,1,7),true,(34651/250000)⟩, ⟨areaIndex (3,7,8),true,(31817/250000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 14,[189, 187, 13],⟨areaIndex (2,3,4),true,(336563/1000000)⟩⟩, .regular ⟨.polynomial 15,[20, 5, 178],⟨areaIndex (2,4,5),true,(166627/500000)⟩⟩,
   .regular ⟨.polynomial 16,[181, 13, 178],⟨areaIndex (3,5,7),true,(78317/250000)⟩⟩, .regular ⟨.polynomial 2,[4, 190, 192, 1, 17],⟨areaIndex (2,5,7),true,(143923/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 180, 0, 183, 11],⟨areaIndex (2,5,8),true,(61117/500000)⟩⟩, .regular ⟨.polynomial 4,[203, 182, 6, 198, 164, 187, 176],⟨areaIndex (2,4,8),true,(59011/500000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 1, 183],⟨areaIndex (2,4,5),true,(41657/125000)⟩⟩, .regular ⟨.polynomial 19,[9],⟨areaIndex (0,3,4),false,(816041/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[9],⟨areaIndex (3,4,5),false,(150709/500000)⟩⟩, .regular ⟨.polynomial 10,[8],⟨areaIndex (2,4,5),false,(663437/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[3],⟨areaIndex (2,3,4),false,(83343/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[183, 200, 206, 208, 204, 5, 193],⟨areaIndex (4,7,8),true,(96353/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(96353/1000000)⟩, ⟨areaIndex (2,3,4),false,(83343/125000)⟩, ⟨areaIndex (2,4,5),false,(663437/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(150709/500000)⟩, ⟨areaIndex (0,3,4),false,(816041/1000000)⟩, ⟨areaIndex (2,4,5),true,(41657/125000)⟩,
   ⟨areaIndex (2,4,8),true,(59011/500000)⟩, ⟨areaIndex (2,5,8),true,(61117/500000)⟩, ⟨areaIndex (2,5,7),true,(143923/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(78317/250000)⟩, ⟨areaIndex (2,4,5),true,(166627/500000)⟩, ⟨areaIndex (2,3,4),true,(336563/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[182, 189, 17, 205, 210, 11, 13],⟨areaIndex (2,3,8),true,(335709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[183, 190, 18, 206, 208, 26, 10],⟨areaIndex (3,7,8),true,(127269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[3, 27, 201, 203, 220, 16, 14],⟨areaIndex (0,1,7),true,(69329/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[4, 28, 202, 204, 5, 6],⟨areaIndex (4,5,7),false,(520403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[0, 192, 4, 193, 16, 219, 1],⟨areaIndex (0,1,8),true,(143401/1000000)⟩⟩, .support 18 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [17, 9] ⟨areaIndex (0,1,3),true,(23007/125000)⟩,
   .regular ⟨.polynomial 12,[1, 218, 211],⟨areaIndex (0,1,4),true,(329401/1000000)⟩⟩, .regular ⟨.polynomial 16,[198, 5, 195],⟨areaIndex (3,5,7),true,(313269/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[2],⟨areaIndex (0,3,4),false,(101993/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[10, 34, 208, 210, 227, 3, 2],⟨areaIndex (0,1,7),true,(69337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[6, 198, 10, 199, 3, 225, 0],⟨areaIndex (0,1,8),true,(8963/62500)⟩⟩, .support 18 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [4, 2] ⟨areaIndex (0,1,3),true,(184087/1000000)⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(184087/1000000)⟩, ⟨areaIndex (0,1,8),true,(8963/62500)⟩, ⟨areaIndex (0,1,7),true,(69337/500000)⟩,
   ⟨areaIndex (0,3,4),false,(101993/125000)⟩, ⟨areaIndex (3,5,7),true,(313269/1000000)⟩, ⟨areaIndex (0,1,4),true,(329401/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(23007/125000)⟩, ⟨areaIndex (0,1,8),true,(143401/1000000)⟩, ⟨areaIndex (4,5,7),false,(520403/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(69329/500000)⟩, ⟨areaIndex (3,7,8),true,(127269/1000000)⟩, ⟨areaIndex (2,3,8),true,(335709/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 12,[1, 224, 217],⟨areaIndex (0,1,4),true,(5147/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[14, 38, 212, 214, 231, 1, 0],⟨areaIndex (0,1,7),true,(3467/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[10, 202, 14, 203, 1, 229, 0],⟨areaIndex (0,1,8),true,(143411/1000000)⟩⟩, .regular ⟨.polynomial 12,[0, 227, 220],⟨areaIndex (0,1,4),true,(329411/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[0],⟨areaIndex (1,3,4),false,(670589/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(670589/1000000)⟩, ⟨areaIndex (0,1,4),true,(329411/1000000)⟩, ⟨areaIndex (0,1,8),true,(143411/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(3467/25000)⟩, ⟨areaIndex (0,1,4),true,(5147/15625)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(670589/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(165301/500000)⟩,
   ⟨areaIndex (2,3,8),true,(335709/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(313269/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hsub : exported.all (state16.contains) = true := by decide +kernel
  intro e he
  exact hb17 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppppStage0
