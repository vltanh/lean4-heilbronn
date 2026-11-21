module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmpppp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppppStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(201211/500000)), ((206651/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((281953/1000000),(33041/40000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((84249/200000),(881851/1000000)), ((119863/1000000),(323779/500000)), ((21133/200000),(172367/250000)), ((264237/1000000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(746317/1000000))]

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
  [⟨areaIndex (2,3,5),false,(480781457/500000000)⟩, ⟨areaIndex (2,3,4),false,(705831543/1000000000)⟩, ⟨areaIndex (1,4,5),false,(33041/40000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,4),false,(371526007653/500000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,1,3),false,(198962623/250000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(281953/1000000)⟩,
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (705831543/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (371526007653/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (281953/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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

def terms10 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation11 : Relation := .fan (0,1,4) 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .fan (1,4,5) 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .fan (2,3,4) 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .fan (2,4,5) 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (3,5,7) 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 7 0 1 3 4

def clause16 : Clause := [(relation16.index facts false).getD []]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18]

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
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   clause17_holds S hs,
   clause18_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 21, 17],⟨areaIndex (3,5,7),false,(775563/1000000)⟩⟩, .regular ⟨.polynomial 1,[39, 29, 36, 31, 8],⟨areaIndex (1,2,5),true,(1616/15625)⟩⟩,
   .regular ⟨.polynomial 2,[24, 21, 23, 22, 3],⟨areaIndex (2,5,7),true,(128591/1000000)⟩⟩, .regular ⟨.polynomial 3,[25, 11, 0, 14, 2],⟨areaIndex (2,5,8),true,(98639/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[34, 13, 26, 29, 2, 18, 7],⟨areaIndex (2,4,8),true,(101101/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 1, 14],⟨areaIndex (2,4,5),true,(14637/50000)⟩⟩,
   .regular ⟨.polynomial 6,[42],⟨areaIndex (1,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 7,[25],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 8,[38],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 9,[24],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 9,[32],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[17, 27, 42, 45, 44, 34, 24],⟨areaIndex (3,4,7),true,(2857/20000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(2857/20000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (1,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,4,5),true,(14637/50000)⟩, ⟨areaIndex (2,4,8),true,(101101/1000000)⟩, ⟨areaIndex (2,5,8),true,(98639/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(128591/1000000)⟩, ⟨areaIndex (1,2,5),true,(1616/15625)⟩, ⟨areaIndex (3,5,7),false,(775563/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[16, 33, 39, 41, 37, 7, 26],⟨areaIndex (4,7,8),true,(18817/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[15, 22, 37, 38, 42, 32, 10],⟨areaIndex (2,7,8),true,(97007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[16, 23, 38, 39, 41, 2, 26],⟨areaIndex (3,7,8),true,(119553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[16, 3, 34, 36, 53, 52, 51],⟨areaIndex (0,1,7),true,(127817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[17, 4, 35, 37, 7, 44, 42],⟨areaIndex (1,5,7),true,(322093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[18, 5, 36, 38, 39, 11],⟨areaIndex (2,5,7),true,(32503/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[19, 6, 37, 39, 8, 33],⟨areaIndex (3,5,7),false,(131147/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[20, 7, 38, 40, 11, 8],⟨areaIndex (4,5,7),false,(285661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 28, 5, 31, 48, 3],⟨areaIndex (1,5,8),true,(26327/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 29, 6, 32, 43, 3],⟨areaIndex (2,5,8),true,(23373/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 30, 9, 31, 58, 57, 6],⟨areaIndex (0,1,8),true,(8059/62500)⟩⟩, .regular ⟨.polynomial 10,[9, 31],⟨areaIndex (2,3,5),true,(696857/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(696857/1000000)⟩, ⟨areaIndex (0,1,8),true,(8059/62500)⟩, ⟨areaIndex (2,5,8),true,(23373/200000)⟩,
   ⟨areaIndex (1,5,8),true,(26327/200000)⟩, ⟨areaIndex (4,5,7),false,(285661/500000)⟩, ⟨areaIndex (3,5,7),false,(131147/200000)⟩,
   ⟨areaIndex (2,5,7),true,(32503/250000)⟩, ⟨areaIndex (1,5,7),true,(322093/1000000)⟩, ⟨areaIndex (0,1,7),true,(127817/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(119553/1000000)⟩, ⟨areaIndex (2,7,8),true,(97007/1000000)⟩, ⟨areaIndex (4,7,8),true,(18817/200000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 11,[1, 56, 49],⟨areaIndex (0,1,4),true,(4921/15625)⟩⟩, .regular ⟨.polynomial 12,[50, 4, 34],⟨areaIndex (1,4,5),true,(63527/200000)⟩⟩,
   .regular ⟨.polynomial 13,[47, 45, 14],⟨areaIndex (2,3,4),true,(6577/20000)⟩⟩, .regular ⟨.polynomial 14,[22, 5, 36],⟨areaIndex (2,4,5),true,(155483/500000)⟩⟩,
   .regular ⟨.polynomial 15,[39, 13, 36],⟨areaIndex (3,5,7),true,(305553/1000000)⟩⟩, .regular ⟨.polynomial 2,[5, 48, 50, 1, 30],⟨areaIndex (2,5,7),true,(13279/100000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 38, 0, 41, 11],⟨areaIndex (2,5,8),true,(23533/200000)⟩⟩, .regular ⟨.polynomial 16,[68, 50, 64, 60, 6, 52, 24],⟨areaIndex (0,2,7),true,(987/10000)⟩⟩,
   .regular ⟨.polynomial 4,[62, 41, 8, 57, 23, 46, 35],⟨areaIndex (2,4,8),true,(5893/50000)⟩⟩, .regular ⟨.polynomial 5,[0, 2, 42],⟨areaIndex (2,4,5),true,(13141/40000)⟩⟩,
   .regular ⟨.polynomial 6,[9],⟨areaIndex (1,3,4),false,(10704/15625)⟩⟩, .regular ⟨.polynomial 9,[11],⟨areaIndex (3,4,5),false,(303143/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(303143/1000000)⟩, ⟨areaIndex (1,3,4),false,(10704/15625)⟩, ⟨areaIndex (2,4,5),true,(13141/40000)⟩,
   ⟨areaIndex (2,4,8),true,(5893/50000)⟩, ⟨areaIndex (0,2,7),true,(987/10000)⟩, ⟨areaIndex (2,5,8),true,(23533/200000)⟩,
   ⟨areaIndex (2,5,7),true,(13279/100000)⟩, ⟨areaIndex (3,5,7),true,(305553/1000000)⟩, ⟨areaIndex (2,4,5),true,(155483/500000)⟩,
   ⟨areaIndex (2,3,4),true,(6577/20000)⟩, ⟨areaIndex (1,4,5),true,(63527/200000)⟩, ⟨areaIndex (0,1,4),true,(4921/15625)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 17,[9],⟨areaIndex (2,4,5),false,(13423/20000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (2,3,4),false,(26859/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[44, 54, 69, 6, 71, 11, 51],⟨areaIndex (3,4,7),true,(14953/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[43, 60, 66, 68, 64, 6, 53],⟨areaIndex (4,7,8),true,(96331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[42, 49, 19, 65, 69, 59, 10],⟨areaIndex (2,7,8),true,(97479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[43, 50, 20, 66, 68, 2, 12],⟨areaIndex (3,7,8),true,(125939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[4, 3, 61, 63, 80, 79, 17],⟨areaIndex (0,1,7),true,(134577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 4, 62, 64, 34, 71, 17],⟨areaIndex (1,5,7),true,(329649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 5, 63, 65, 20, 10],⟨areaIndex (2,5,7),true,(2219/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 6, 64, 66, 35, 60],⟨areaIndex (3,5,7),false,(642879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 7, 65, 67, 9, 10],⟨areaIndex (4,5,7),false,(263613/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 55, 5, 58, 75, 3],⟨areaIndex (1,5,8),true,(135361/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(135361/1000000)⟩, ⟨areaIndex (4,5,7),false,(263613/500000)⟩, ⟨areaIndex (3,5,7),false,(642879/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(2219/15625)⟩, ⟨areaIndex (1,5,7),true,(329649/1000000)⟩, ⟨areaIndex (0,1,7),true,(134577/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(125939/1000000)⟩, ⟨areaIndex (2,7,8),true,(97479/1000000)⟩, ⟨areaIndex (4,7,8),true,(96331/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(14953/100000)⟩, ⟨areaIndex (2,3,4),false,(26859/40000)⟩, ⟨areaIndex (2,4,5),false,(13423/20000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 56, 6, 59, 24, 3],⟨areaIndex (2,5,8),true,(15169/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 57, 9, 58, 24, 84, 6],⟨areaIndex (0,1,8),true,(139483/1000000)⟩⟩,
   .support 18 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [25, 55] ⟨areaIndex (0,1,3),true,(188419/1000000)⟩, .regular ⟨.polynomial 10,[10, 59],⟨areaIndex (2,3,5),true,(697329/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[2, 84, 77],⟨areaIndex (0,1,4),true,(325483/1000000)⟩⟩, .regular ⟨.polynomial 12,[78, 5, 62],⟨areaIndex (1,4,5),true,(321361/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[75, 73, 15],⟨areaIndex (2,3,4),true,(33553/100000)⟩⟩, .regular ⟨.polynomial 14,[22, 6, 64],⟨areaIndex (2,4,5),true,(83053/250000)⟩⟩,
   .regular ⟨.polynomial 15,[67, 14, 64],⟨areaIndex (3,5,7),true,(311939/1000000)⟩⟩, .regular ⟨.polynomial 2,[5, 76, 78, 1, 19],⟨areaIndex (2,5,7),true,(2228/15625)⟩⟩,
   .regular ⟨.polynomial 3,[6, 66, 0, 69, 12],⟨areaIndex (2,5,8),true,(3797/31250)⟩⟩, .regular ⟨.polynomial 16,[8, 78, 92, 88, 6, 80, 24],⟨areaIndex (0,2,7),true,(2691/25000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(2691/25000)⟩, ⟨areaIndex (2,5,8),true,(3797/31250)⟩, ⟨areaIndex (2,5,7),true,(2228/15625)⟩,
   ⟨areaIndex (3,5,7),true,(311939/1000000)⟩, ⟨areaIndex (2,4,5),true,(83053/250000)⟩, ⟨areaIndex (2,3,4),true,(33553/100000)⟩,
   ⟨areaIndex (1,4,5),true,(321361/1000000)⟩, ⟨areaIndex (0,1,4),true,(325483/1000000)⟩, ⟨areaIndex (2,3,5),true,(697329/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(188419/1000000)⟩, ⟨areaIndex (0,1,8),true,(139483/1000000)⟩, ⟨areaIndex (2,5,8),true,(15169/125000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 4,[90, 69, 8, 85, 51, 74, 63],⟨areaIndex (2,4,8),true,(7369/62500)⟩⟩, .regular ⟨.polynomial 5,[0, 2, 70],⟨areaIndex (2,4,5),true,(41551/125000)⟩⟩,
   .regular ⟨.polynomial 6,[9],⟨areaIndex (1,3,4),false,(674517/1000000)⟩⟩, .regular ⟨.polynomial 9,[11],⟨areaIndex (3,4,5),false,(302671/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[9],⟨areaIndex (2,4,5),false,(66447/100000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (2,3,4),false,(83449/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[72, 82, 97, 6, 99, 11, 79],⟨areaIndex (3,4,7),true,(6017/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[71, 88, 94, 96, 92, 6, 81],⟨areaIndex (4,7,8),true,(96337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[70, 77, 20, 93, 97, 87, 10],⟨areaIndex (2,7,8),true,(98583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[71, 78, 21, 94, 96, 2, 12],⟨areaIndex (3,7,8),true,(6353/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[4, 3, 89, 91, 108, 19, 17],⟨areaIndex (0,1,7),true,(69339/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 4, 90, 92, 62, 99, 17],⟨areaIndex (1,5,7),true,(165231/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(165231/500000)⟩, ⟨areaIndex (0,1,7),true,(69339/500000)⟩, ⟨areaIndex (3,7,8),true,(6353/50000)⟩,
   ⟨areaIndex (2,7,8),true,(98583/1000000)⟩, ⟨areaIndex (4,7,8),true,(96337/1000000)⟩, ⟨areaIndex (3,4,7),true,(6017/40000)⟩,
   ⟨areaIndex (2,3,4),false,(83449/125000)⟩, ⟨areaIndex (2,4,5),false,(66447/100000)⟩, ⟨areaIndex (3,4,5),false,(302671/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(674517/1000000)⟩, ⟨areaIndex (2,4,5),true,(41551/125000)⟩, ⟨areaIndex (2,4,8),true,(7369/62500)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 5, 91, 93, 20, 10],⟨areaIndex (2,5,7),true,(143449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 6, 92, 94, 63, 88],⟨areaIndex (3,5,7),false,(641343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 7, 93, 95, 9, 10],⟨areaIndex (4,5,7),false,(16297/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 83, 5, 86, 103, 3],⟨areaIndex (1,5,8),true,(135803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 84, 6, 87, 24, 3],⟨areaIndex (2,5,8),true,(121919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 85, 9, 86, 24, 112, 6],⟨areaIndex (0,1,8),true,(35651/250000)⟩⟩,
   .support 18 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [25, 83] ⟨areaIndex (0,1,3),true,(48681/250000)⟩, .regular ⟨.polynomial 10,[10, 87],⟨areaIndex (2,3,5),true,(698433/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[2, 112, 105],⟨areaIndex (0,1,4),true,(82151/250000)⟩⟩, .regular ⟨.polynomial 12,[106, 5, 90],⟨areaIndex (1,4,5),true,(321803/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[103, 101, 15],⟨areaIndex (2,3,4),true,(13457/40000)⟩⟩, .regular ⟨.polynomial 14,[22, 6, 92],⟨areaIndex (2,4,5),true,(332823/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(332823/1000000)⟩, ⟨areaIndex (2,3,4),true,(13457/40000)⟩, ⟨areaIndex (1,4,5),true,(321803/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(82151/250000)⟩, ⟨areaIndex (2,3,5),true,(698433/1000000)⟩, ⟨areaIndex (0,1,3),true,(48681/250000)⟩,
   ⟨areaIndex (0,1,8),true,(35651/250000)⟩, ⟨areaIndex (2,5,8),true,(121919/1000000)⟩, ⟨areaIndex (1,5,8),true,(135803/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(16297/31250)⟩, ⟨areaIndex (3,5,7),false,(641343/1000000)⟩, ⟨areaIndex (2,5,7),true,(143449/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 15,[95, 14, 92],⟨areaIndex (3,5,7),true,(15653/50000)⟩⟩, .regular ⟨.polynomial 2,[5, 104, 106, 1, 19],⟨areaIndex (2,5,7),true,(7183/50000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 94, 0, 97, 12],⟨areaIndex (2,5,8),true,(12211/100000)⟩⟩, .regular ⟨.polynomial 16,[8, 106, 120, 116, 6, 108, 24],⟨areaIndex (0,2,7),true,(55311/500000)⟩⟩,
   .regular ⟨.polynomial 4,[118, 97, 8, 113, 79, 102, 91],⟨areaIndex (2,4,8),true,(14751/125000)⟩⟩, .regular ⟨.polynomial 5,[0, 2, 98],⟨areaIndex (2,4,5),true,(166559/500000)⟩⟩,
   .regular ⟨.polynomial 6,[9],⟨areaIndex (1,3,4),false,(167849/250000)⟩⟩, .regular ⟨.polynomial 9,[11],⟨areaIndex (3,4,5),false,(301567/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[9],⟨areaIndex (2,4,5),false,(26543/40000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (2,3,4),false,(333441/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[100, 110, 125, 6, 127, 11, 107],⟨areaIndex (3,4,7),true,(30109/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[99, 116, 122, 124, 120, 6, 109],⟨areaIndex (4,7,8),true,(96351/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(96351/1000000)⟩, ⟨areaIndex (3,4,7),true,(30109/200000)⟩, ⟨areaIndex (2,3,4),false,(333441/500000)⟩,
   ⟨areaIndex (2,4,5),false,(26543/40000)⟩, ⟨areaIndex (3,4,5),false,(301567/1000000)⟩, ⟨areaIndex (1,3,4),false,(167849/250000)⟩,
   ⟨areaIndex (2,4,5),true,(166559/500000)⟩, ⟨areaIndex (2,4,8),true,(14751/125000)⟩, ⟨areaIndex (0,2,7),true,(55311/500000)⟩,
   ⟨areaIndex (2,5,8),true,(12211/100000)⟩, ⟨areaIndex (2,5,7),true,(7183/50000)⟩, ⟨areaIndex (3,5,7),true,(15653/50000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[98, 105, 20, 121, 125, 115, 10],⟨areaIndex (2,7,8),true,(98703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[99, 106, 21, 122, 124, 2, 12],⟨areaIndex (3,7,8),true,(31809/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[4, 3, 117, 119, 136, 19, 17],⟨areaIndex (0,1,7),true,(70021/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 4, 118, 120, 90, 127, 17],⟨areaIndex (1,5,7),true,(330579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 5, 119, 121, 20, 10],⟨areaIndex (2,5,7),true,(71927/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 6, 120, 122, 91, 116],⟨areaIndex (3,5,7),false,(32053/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 7, 121, 123, 9, 10],⟨areaIndex (4,5,7),false,(520553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 111, 5, 114, 131, 3],⟨areaIndex (1,5,8),true,(3397/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 112, 6, 115, 24, 3],⟨areaIndex (2,5,8),true,(7637/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 113, 9, 114, 24, 140, 6],⟨areaIndex (0,1,8),true,(17937/125000)⟩⟩,
   .support 18 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [25, 111] ⟨areaIndex (0,1,3),true,(196591/1000000)⟩, .regular ⟨.polynomial 10,[10, 115],⟨areaIndex (2,3,5),true,(698553/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(698553/1000000)⟩, ⟨areaIndex (0,1,3),true,(196591/1000000)⟩, ⟨areaIndex (0,1,8),true,(17937/125000)⟩,
   ⟨areaIndex (2,5,8),true,(7637/62500)⟩, ⟨areaIndex (1,5,8),true,(3397/25000)⟩, ⟨areaIndex (4,5,7),false,(520553/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(32053/50000)⟩, ⟨areaIndex (2,5,7),true,(71927/500000)⟩, ⟨areaIndex (1,5,7),true,(330579/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(70021/500000)⟩, ⟨areaIndex (3,7,8),true,(31809/250000)⟩, ⟨areaIndex (2,7,8),true,(98703/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 11,[2, 140, 133],⟨areaIndex (0,1,4),true,(41187/125000)⟩⟩, .regular ⟨.polynomial 12,[134, 5, 118],⟨areaIndex (1,4,5),true,(8047/25000)⟩⟩,
   .regular ⟨.polynomial 13,[131, 129, 15],⟨areaIndex (2,3,4),true,(67309/200000)⟩⟩, .regular ⟨.polynomial 14,[22, 6, 120],⟨areaIndex (2,4,5),true,(833/2500)⟩⟩,
   .regular ⟨.polynomial 15,[123, 14, 120],⟨areaIndex (3,5,7),true,(78309/250000)⟩⟩, .regular ⟨.polynomial 2,[5, 132, 134, 1, 19],⟨areaIndex (2,5,7),true,(143883/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 122, 0, 125, 12],⟨areaIndex (2,5,8),true,(61107/500000)⟩⟩, .regular ⟨.polynomial 16,[8, 134, 148, 144, 6, 136, 24],⟨areaIndex (0,2,7),true,(55759/500000)⟩⟩,
   .regular ⟨.polynomial 4,[146, 125, 8, 141, 107, 130, 119],⟨areaIndex (2,4,8),true,(118019/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 2, 126],⟨areaIndex (2,4,5),true,(333233/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[9],⟨areaIndex (1,3,4),false,(83813/125000)⟩⟩, .regular ⟨.polynomial 9,[11],⟨areaIndex (3,4,5),false,(301447/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(301447/1000000)⟩, ⟨areaIndex (1,3,4),false,(83813/125000)⟩, ⟨areaIndex (2,4,5),true,(333233/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(118019/1000000)⟩, ⟨areaIndex (0,2,7),true,(55759/500000)⟩, ⟨areaIndex (2,5,8),true,(61107/500000)⟩,
   ⟨areaIndex (2,5,7),true,(143883/1000000)⟩, ⟨areaIndex (3,5,7),true,(78309/250000)⟩, ⟨areaIndex (2,4,5),true,(833/2500)⟩,
   ⟨areaIndex (2,3,4),true,(67309/200000)⟩, ⟨areaIndex (1,4,5),true,(8047/25000)⟩, ⟨areaIndex (0,1,4),true,(41187/125000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 17,[9],⟨areaIndex (2,4,5),false,(132691/200000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (2,3,4),false,(666767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[128, 138, 153, 6, 155, 11, 135],⟨areaIndex (3,4,7),true,(150561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[127, 144, 150, 152, 148, 6, 137],⟨areaIndex (4,7,8),true,(3011/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[126, 133, 20, 149, 153, 143, 10],⟨areaIndex (2,7,8),true,(12341/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[127, 134, 21, 150, 152, 2, 12],⟨areaIndex (3,7,8),true,(3977/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[4, 3, 145, 147, 164, 19, 17],⟨areaIndex (0,1,7),true,(70217/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 4, 146, 148, 118, 155, 17],⟨areaIndex (1,5,7),true,(330599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 5, 147, 149, 20, 10],⟨areaIndex (2,5,7),true,(17989/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 6, 148, 150, 119, 144],⟨areaIndex (3,5,7),false,(320507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 7, 149, 151, 9, 10],⟨areaIndex (4,5,7),false,(20817/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 139, 5, 142, 159, 3],⟨areaIndex (1,5,8),true,(135893/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(135893/1000000)⟩, ⟨areaIndex (4,5,7),false,(20817/40000)⟩, ⟨areaIndex (3,5,7),false,(320507/500000)⟩,
   ⟨areaIndex (2,5,7),true,(17989/125000)⟩, ⟨areaIndex (1,5,7),true,(330599/1000000)⟩, ⟨areaIndex (0,1,7),true,(70217/500000)⟩,
   ⟨areaIndex (3,7,8),true,(3977/31250)⟩, ⟨areaIndex (2,7,8),true,(12341/125000)⟩, ⟨areaIndex (4,7,8),true,(3011/31250)⟩,
   ⟨areaIndex (3,4,7),true,(150561/1000000)⟩, ⟨areaIndex (2,3,4),false,(666767/1000000)⟩, ⟨areaIndex (2,4,5),false,(132691/200000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 140, 6, 143, 24, 3],⟨areaIndex (2,5,8),true,(122227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 141, 9, 142, 24, 168, 6],⟨areaIndex (0,1,8),true,(71869/500000)⟩⟩,
   .support 18 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [25, 139] ⟨areaIndex (0,1,3),true,(1577/8000)⟩, .regular ⟨.polynomial 10,[10, 143],⟨areaIndex (2,3,5),true,(349289/500000)⟩⟩,
   .regular ⟨.polynomial 11,[2, 168, 161],⟨areaIndex (0,1,4),true,(164869/500000)⟩⟩, .regular ⟨.polynomial 12,[162, 5, 146],⟨areaIndex (1,4,5),true,(321893/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[159, 157, 15],⟨areaIndex (2,3,4),true,(336561/1000000)⟩⟩, .regular ⟨.polynomial 14,[22, 6, 148],⟨areaIndex (2,4,5),true,(166623/500000)⟩⟩,
   .regular ⟨.polynomial 15,[151, 14, 148],⟨areaIndex (3,5,7),true,(19579/62500)⟩⟩, .regular ⟨.polynomial 2,[5, 160, 162, 1, 19],⟨areaIndex (2,5,7),true,(143917/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 150, 0, 153, 12],⟨areaIndex (2,5,8),true,(122231/1000000)⟩⟩, .regular ⟨.polynomial 16,[8, 162, 176, 172, 6, 164, 24],⟨areaIndex (0,2,7),true,(55887/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(55887/500000)⟩, ⟨areaIndex (2,5,8),true,(122231/1000000)⟩, ⟨areaIndex (2,5,7),true,(143917/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(19579/62500)⟩, ⟨areaIndex (2,4,5),true,(166623/500000)⟩, ⟨areaIndex (2,3,4),true,(336561/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(321893/1000000)⟩, ⟨areaIndex (0,1,4),true,(164869/500000)⟩, ⟨areaIndex (2,3,5),true,(349289/500000)⟩,
   ⟨areaIndex (0,1,3),true,(1577/8000)⟩, ⟨areaIndex (0,1,8),true,(71869/500000)⟩, ⟨areaIndex (2,5,8),true,(122227/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 4,[174, 153, 8, 169, 135, 158, 147],⟨areaIndex (2,4,8),true,(118021/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 2, 154],⟨areaIndex (2,4,5),true,(83313/250000)⟩⟩,
   .regular ⟨.polynomial 9,[10],⟨areaIndex (3,4,5),false,(150711/500000)⟩⟩, .regular ⟨.polynomial 17,[8],⟨areaIndex (2,4,5),false,(663439/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (2,3,4),false,(166687/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[155, 165, 180, 5, 182, 10, 162],⟨areaIndex (3,4,7),true,(150563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[152, 159, 18, 175, 179, 169, 8],⟨areaIndex (2,7,8),true,(24683/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[153, 160, 19, 176, 178, 1, 10],⟨areaIndex (3,7,8),true,(31817/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[3, 2, 171, 173, 190, 17, 15],⟨areaIndex (0,1,7),true,(2196/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[4, 3, 172, 174, 144, 181, 15],⟨areaIndex (1,5,7),true,(165301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 4, 173, 175, 18, 8],⟨areaIndex (2,5,7),true,(71961/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 5, 174, 176, 145, 170],⟨areaIndex (3,5,7),false,(320503/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(320503/500000)⟩, ⟨areaIndex (2,5,7),true,(71961/500000)⟩, ⟨areaIndex (1,5,7),true,(165301/500000)⟩,
   ⟨areaIndex (0,1,7),true,(2196/15625)⟩, ⟨areaIndex (3,7,8),true,(31817/250000)⟩, ⟨areaIndex (2,7,8),true,(24683/250000)⟩,
   ⟨areaIndex (3,4,7),true,(150563/1000000)⟩, ⟨areaIndex (2,3,4),false,(166687/250000)⟩, ⟨areaIndex (2,4,5),false,(663439/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(150711/500000)⟩, ⟨areaIndex (2,4,5),true,(83313/250000)⟩, ⟨areaIndex (2,4,8),true,(118021/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 6, 175, 177, 8, 9],⟨areaIndex (4,5,7),false,(260203/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 165, 5, 168, 185, 3],⟨areaIndex (1,5,8),true,(27179/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 166, 6, 169, 22, 3],⟨areaIndex (2,5,8),true,(122233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 167, 35, 168, 22, 194, 6],⟨areaIndex (0,1,8),true,(143803/1000000)⟩⟩,
   .support 18 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [23, 165] ⟨areaIndex (0,1,3),true,(19727/100000)⟩, .regular ⟨.polynomial 10,[10, 169],⟨areaIndex (2,3,5),true,(349291/500000)⟩⟩,
   .regular ⟨.polynomial 11,[2, 194, 187],⟨areaIndex (0,1,4),true,(329803/1000000)⟩⟩, .regular ⟨.polynomial 13,[184, 182, 13],⟨areaIndex (2,3,4),true,(336563/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[19, 5, 173],⟨areaIndex (2,4,5),true,(166627/500000)⟩⟩, .regular ⟨.polynomial 15,[176, 13, 173],⟨areaIndex (3,5,7),true,(78317/250000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 185, 187, 1, 17],⟨areaIndex (2,5,7),true,(143923/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 175, 0, 178, 11],⟨areaIndex (2,5,8),true,(61117/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(61117/500000)⟩, ⟨areaIndex (2,5,7),true,(143923/1000000)⟩, ⟨areaIndex (3,5,7),true,(78317/250000)⟩,
   ⟨areaIndex (2,4,5),true,(166627/500000)⟩, ⟨areaIndex (2,3,4),true,(336563/1000000)⟩, ⟨areaIndex (0,1,4),true,(329803/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(349291/500000)⟩, ⟨areaIndex (0,1,3),true,(19727/100000)⟩, ⟨areaIndex (0,1,8),true,(143803/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(122233/1000000)⟩, ⟨areaIndex (1,5,8),true,(27179/200000)⟩, ⟨areaIndex (4,5,7),false,(260203/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 4,[198, 177, 6, 193, 159, 182, 171],⟨areaIndex (2,4,8),true,(59011/500000)⟩⟩, .regular ⟨.polynomial 5,[0, 1, 178],⟨areaIndex (2,4,5),true,(41657/125000)⟩⟩,
   .regular ⟨.polynomial 9,[8],⟨areaIndex (3,4,5),false,(150709/500000)⟩⟩, .regular ⟨.polynomial 17,[7],⟨areaIndex (2,4,5),false,(663437/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (2,3,4),false,(83343/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[177, 194, 200, 202, 198, 4, 187],⟨areaIndex (4,7,8),true,(96353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[176, 183, 16, 199, 201, 24, 8],⟨areaIndex (3,7,8),true,(127269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[2, 25, 194, 196, 213, 14, 12],⟨areaIndex (0,1,7),true,(70287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[3, 26, 195, 197, 4, 5],⟨areaIndex (4,5,7),false,(520403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[0, 185, 3, 186, 14, 212, 1],⟨areaIndex (0,1,8),true,(7191/50000)⟩⟩,
   .support 18 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [15, 183] ⟨areaIndex (0,1,3),true,(197309/1000000)⟩, .regular ⟨.polynomial 11,[1, 211, 204],⟨areaIndex (0,1,4),true,(16491/50000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(16491/50000)⟩, ⟨areaIndex (0,1,3),true,(197309/1000000)⟩, ⟨areaIndex (0,1,8),true,(7191/50000)⟩,
   ⟨areaIndex (4,5,7),false,(520403/1000000)⟩, ⟨areaIndex (0,1,7),true,(70287/500000)⟩, ⟨areaIndex (3,7,8),true,(127269/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(96353/1000000)⟩, ⟨areaIndex (2,3,4),false,(83343/125000)⟩, ⟨areaIndex (2,4,5),false,(663437/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(150709/500000)⟩, ⟨areaIndex (2,4,5),true,(41657/125000)⟩, ⟨areaIndex (2,4,8),true,(59011/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 15,[191, 5, 188],⟨areaIndex (3,5,7),true,(313269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 31, 200, 202, 219, 2, 1],⟨areaIndex (0,1,7),true,(140581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[5, 190, 8, 191, 2, 217, 0],⟨areaIndex (0,1,8),true,(8989/62500)⟩⟩, .support 18 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [3, 188] ⟨areaIndex (0,1,3),true,(197319/1000000)⟩,
   .regular ⟨.polynomial 11,[1, 216, 209],⟨areaIndex (0,1,4),true,(10307/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[12, 35, 204, 206, 223, 1, 0],⟨areaIndex (0,1,7),true,(140583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[9, 194, 12, 195, 1, 221, 0],⟨areaIndex (0,1,8),true,(5753/40000)⟩⟩, .regular ⟨.polynomial 11,[0, 219, 212],⟨areaIndex (0,1,4),true,(13193/40000)⟩⟩,
   .regular ⟨.polynomial 6,[0],⟨areaIndex (1,3,4),false,(26807/40000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(26807/40000)⟩, ⟨areaIndex (0,1,4),true,(13193/40000)⟩, ⟨areaIndex (0,1,8),true,(5753/40000)⟩,
   ⟨areaIndex (0,1,7),true,(140583/1000000)⟩, ⟨areaIndex (0,1,4),true,(10307/31250)⟩, ⟨areaIndex (0,1,3),true,(197319/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(8989/62500)⟩, ⟨areaIndex (0,1,7),true,(140581/1000000)⟩, ⟨areaIndex (3,5,7),true,(313269/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(26807/40000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(313269/1000000)⟩,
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
  have hsub : exported.all (state15.contains) = true := by decide +kernel
  intro e he
  exact hb16 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppppStage1
