module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(692393/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((42747/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((79249/250000),(907/1000)), ((119863/1000000),(865791/1000000)), ((21133/200000),(645551/1000000)), ((212863/1000000),(177089/200000)), ((71/100),(1)), ((119863/1000000),(595037/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true, Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,3),false,(881585595239/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(818980441199/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123580509/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (881585595239/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (818980441199/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .six 0 1 2 3 5 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 0 8 1 3 4 5

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 1 3 0 2 5 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 4 8 0 2 3 5

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (0,1,3,7)

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (0,2,3,7)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,3,5,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (2,4,5,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def terms11 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation17 : Relation := .fan (0,1,3) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (0,2,3) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (0,3,5) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (2,5,7) 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨2,0,3,5,8⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 5 0 1 3 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 5 0 3 4 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,5,7) 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (3,8,9) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 2 5 0 3 8 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   clause11_holds S hbox hs,
   clause12_holds S hs,
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 21, 13],⟨areaIndex (2,5,7),false,(194851/250000)⟩⟩, .regular ⟨.polynomial 1,[40, 28, 39, 29, 9],⟨areaIndex (3,5,7),true,(110489/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[24, 12, 19, 0, 1],⟨areaIndex (3,5,8),true,(95993/1000000)⟩⟩, .regular ⟨.polynomial 3,[1, 49, 21, 48, 24, 47, 4],⟨areaIndex (0,1,7),true,(100233/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[33, 37, 20, 47, 32, 39, 6],⟨areaIndex (0,3,8),true,(22491/200000)⟩⟩, .regular ⟨.polynomial 5,[46, 32, 23, 50, 39, 37, 8],⟨areaIndex (0,2,7),true,(113553/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[48, 17, 28, 41, 47, 20, 12],⟨areaIndex (2,4,8),true,(112639/1000000)⟩⟩, .regular ⟨.polynomial 7,[3, 45, 34],⟨areaIndex (0,1,3),true,(286233/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 46, 29],⟨areaIndex (0,2,3),true,(299553/1000000)⟩⟩, .regular ⟨.polynomial 9,[4, 42, 6],⟨areaIndex (0,3,5),true,(37681/125000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 27, 21],⟨areaIndex (2,4,5),true,(298639/1000000)⟩⟩, .regular ⟨.polynomial 11,[27],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,4,5),true,(298639/1000000)⟩, ⟨areaIndex (0,3,5),true,(37681/125000)⟩,
   ⟨areaIndex (0,2,3),true,(299553/1000000)⟩, ⟨areaIndex (0,1,3),true,(286233/1000000)⟩, ⟨areaIndex (2,4,8),true,(112639/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(113553/1000000)⟩, ⟨areaIndex (0,3,8),true,(22491/200000)⟩, ⟨areaIndex (0,1,7),true,(100233/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(95993/1000000)⟩, ⟨areaIndex (3,5,7),true,(110489/1000000)⟩, ⟨areaIndex (2,5,7),false,(194851/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[48],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 13,[29],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 14,[37],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 14,[4],⟨areaIndex (2,3,4),false,(701361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[24, 43, 54, 12, 60, 19],⟨areaIndex (1,5,7),false,(754731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[25, 44, 55, 13, 4, 48, 3],⟨areaIndex (2,5,7),false,(658767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[26, 45, 56, 14, 8, 46],⟨areaIndex (3,5,7),true,(56519/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[24, 30, 52, 54, 15, 45, 44],⟨areaIndex (1,7,8),true,(363/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[25, 31, 53, 55, 11, 43, 42],⟨areaIndex (2,3,8),true,(66241/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[26, 32, 54, 56, 15, 40, 39],⟨areaIndex (2,7,8),true,(117757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[27, 33, 55, 57, 60, 37, 3],⟨areaIndex (3,7,8),true,(95401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,5, false⟩,[6, 33, 3, 47, 51, 4],⟨areaIndex (3,5,8),true,(19889/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(19889/200000)⟩, ⟨areaIndex (3,7,8),true,(95401/1000000)⟩, ⟨areaIndex (2,7,8),true,(117757/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(66241/200000)⟩, ⟨areaIndex (1,7,8),true,(363/3125)⟩, ⟨areaIndex (3,5,7),true,(56519/500000)⟩,
   ⟨areaIndex (2,5,7),false,(658767/1000000)⟩, ⟨areaIndex (1,5,7),false,(754731/1000000)⟩, ⟨areaIndex (2,3,4),false,(701361/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[8, 39, 43, 45, 11, 14, 60],⟨areaIndex (0,5,7),true,(35247/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 6, 43, 46, 71, 17, 69],⟨areaIndex (0,1,7),true,(152439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[12, 2, 43, 5, 17, 13],⟨areaIndex (0,2,8),true,(33149/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[13, 3, 44, 6, 27, 15],⟨areaIndex (3,8,9),false,(674323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[10, 38, 6, 45, 51, 44, 43],⟨areaIndex (3,4,8),true,(59629/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[11, 39, 7, 46, 51, 10],⟨areaIndex (3,5,8),true,(113931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[2, 39, 42, 7, 21, 3, 70],⟨areaIndex (0,2,7),true,(126947/1000000)⟩⟩, .regular ⟨.polynomial 15,[8, 41],⟨areaIndex (1,3,5),true,(695251/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 42],⟨areaIndex (2,3,5),true,(695251/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 71, 60],⟨areaIndex (0,1,3),true,(338439/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[3, 72, 55],⟨areaIndex (0,2,3),true,(312947/1000000)⟩⟩, .regular ⟨.polynomial 19,[30, 68, 5],⟨areaIndex (0,3,5),true,(159693/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(159693/500000)⟩, ⟨areaIndex (0,2,3),true,(312947/1000000)⟩, ⟨areaIndex (0,1,3),true,(338439/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(695251/1000000)⟩, ⟨areaIndex (1,3,5),true,(695251/1000000)⟩, ⟨areaIndex (0,2,7),true,(126947/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(113931/1000000)⟩, ⟨areaIndex (3,4,8),true,(59629/500000)⟩, ⟨areaIndex (3,8,9),false,(674323/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(33149/250000)⟩, ⟨areaIndex (0,1,7),true,(152439/1000000)⟩, ⟨areaIndex (0,5,7),true,(35247/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 20,[53, 14, 46],⟨areaIndex (2,5,7),true,(303757/1000000)⟩⟩, .regular ⟨.polynomial 21,[83, 4, 24, 69, 44],⟨areaIndex (1,2,5),true,(4111/40000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 27, 25, 61, 24],⟨areaIndex (0,2,4),true,(188863/1000000)⟩⟩, .regular ⟨.polynomial 23,[4, 56, 26, 18, 25],⟨areaIndex (0,2,8),true,(133969/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 67, 78, 8, 48],⟨areaIndex (3,5,7),true,(115217/1000000)⟩⟩, .regular ⟨.polynomial 24,[2, 57, 77, 64, 26],⟨areaIndex (0,3,4),true,(132323/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 52, 59, 1, 24],⟨areaIndex (3,5,8),true,(7151/62500)⟩⟩, .regular ⟨.polynomial 5,[30, 70, 6, 9, 18, 75, 46],⟨areaIndex (0,2,7),true,(4891/31250)⟩⟩,
   .regular ⟨.polynomial 25,[10, 7, 71, 31, 82, 6, 30],⟨areaIndex (0,1,7),true,(152489/1000000)⟩⟩, .regular ⟨.polynomial 26,[3, 62, 16, 32, 80, 12, 30],⟨areaIndex (0,3,8),true,(30579/200000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 57, 13, 81, 33, 17, 52],⟨areaIndex (2,4,8),true,(28867/200000)⟩⟩, .regular ⟨.polynomial 7,[2, 85, 74],⟨areaIndex (0,1,3),true,(338489/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(338489/1000000)⟩, ⟨areaIndex (2,4,8),true,(28867/200000)⟩, ⟨areaIndex (0,3,8),true,(30579/200000)⟩,
   ⟨areaIndex (0,1,7),true,(152489/1000000)⟩, ⟨areaIndex (0,2,7),true,(4891/31250)⟩, ⟨areaIndex (3,5,8),true,(7151/62500)⟩,
   ⟨areaIndex (0,3,4),true,(132323/1000000)⟩, ⟨areaIndex (3,5,7),true,(115217/1000000)⟩, ⟨areaIndex (0,2,8),true,(133969/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(188863/1000000)⟩, ⟨areaIndex (1,2,5),true,(4111/40000)⟩, ⟨areaIndex (2,5,7),true,(303757/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 8,[4, 86, 69],⟨areaIndex (0,2,3),true,(21407/62500)⟩⟩, .regular ⟨.polynomial 9,[3, 82, 6],⟨areaIndex (0,3,5),true,(360311/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 67, 61],⟨areaIndex (2,4,5),true,(66067/200000)⟩⟩, .regular ⟨.polynomial 14,[0],⟨areaIndex (2,3,4),false,(133933/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[60, 79, 90, 7, 39, 14, 38],⟨areaIndex (2,5,7),false,(657657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[61, 80, 91, 8, 3, 21],⟨areaIndex (3,5,7),true,(23973/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[59, 65, 87, 89, 5, 77, 21],⟨areaIndex (2,3,8),true,(42063/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[60, 66, 88, 90, 11, 74, 18],⟨areaIndex (2,7,8),true,(125873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[61, 67, 89, 91, 94, 71, 2],⟨areaIndex (3,7,8),true,(4811/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[5, 72, 76, 78, 17, 11, 92],⟨areaIndex (0,7,8),true,(107007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[44, 4, 21, 79, 104, 10, 102],⟨areaIndex (0,1,7),true,(87607/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[45, 16, 76, 4, 10, 46],⟨areaIndex (0,2,8),true,(13863/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(13863/100000)⟩, ⟨areaIndex (0,1,7),true,(87607/500000)⟩, ⟨areaIndex (0,7,8),true,(107007/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(4811/50000)⟩, ⟨areaIndex (2,7,8),true,(125873/1000000)⟩, ⟨areaIndex (2,3,8),true,(42063/125000)⟩,
   ⟨areaIndex (3,5,7),true,(23973/200000)⟩, ⟨areaIndex (2,5,7),false,(657657/1000000)⟩, ⟨areaIndex (2,3,4),false,(133933/200000)⟩,
   ⟨areaIndex (2,4,5),true,(66067/200000)⟩, ⟨areaIndex (0,3,5),true,(360311/1000000)⟩, ⟨areaIndex (0,2,3),true,(21407/62500)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[7, 70, 4, 77, 83, 76, 75],⟨areaIndex (3,4,8),true,(59651/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[8, 71, 5, 78, 28, 7],⟨areaIndex (3,5,8),true,(57633/500000)⟩⟩,
   .regular ⟨.polynomial 15,[5, 72],⟨areaIndex (1,3,5),true,(69607/100000)⟩⟩, .regular ⟨.polynomial 16,[6, 73],⟨areaIndex (2,3,5),true,(69607/100000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 102, 91],⟨areaIndex (0,1,3),true,(180607/500000)⟩⟩, .regular ⟨.polynomial 19,[19, 98, 3],⟨areaIndex (0,3,5),true,(361161/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[99, 8, 76],⟨areaIndex (0,5,7),true,(293007/1000000)⟩⟩, .regular ⟨.polynomial 20,[84, 11, 77],⟨areaIndex (2,5,7),true,(311873/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[114, 4, 55, 100, 75],⟨areaIndex (1,2,5),true,(102861/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 96, 107, 6, 77],⟨areaIndex (3,5,7),true,(60027/500000)⟩⟩,
   .regular ⟨.polynomial 28,[21, 86, 4, 93, 56],⟨areaIndex (0,3,4),true,(29243/200000)⟩⟩, .regular ⟨.polynomial 2,[7, 81, 88, 1, 18],⟨areaIndex (3,5,8),true,(7213/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(7213/62500)⟩, ⟨areaIndex (0,3,4),true,(29243/200000)⟩, ⟨areaIndex (3,5,7),true,(60027/500000)⟩,
   ⟨areaIndex (1,2,5),true,(102861/1000000)⟩, ⟨areaIndex (2,5,7),true,(311873/1000000)⟩, ⟨areaIndex (0,5,7),true,(293007/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(361161/1000000)⟩, ⟨areaIndex (0,1,3),true,(180607/500000)⟩, ⟨areaIndex (2,3,5),true,(69607/100000)⟩,
   ⟨areaIndex (1,3,5),true,(69607/100000)⟩, ⟨areaIndex (3,5,8),true,(57633/500000)⟩, ⟨areaIndex (3,4,8),true,(59651/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 5,[59, 99, 4, 7, 5, 104, 75],⟨areaIndex (0,2,7),true,(33499/200000)⟩⟩, .regular ⟨.polynomial 26,[2, 90, 12, 60, 108, 9, 58],⟨areaIndex (0,3,8),true,(154809/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[25, 85, 10, 109, 61, 13, 80],⟨areaIndex (2,4,8),true,(3689/25000)⟩⟩, .regular ⟨.polynomial 8,[2, 113, 96],⟨areaIndex (0,2,3),true,(70699/200000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 109, 4],⟨areaIndex (0,3,5),true,(363217/1000000)⟩⟩, .regular ⟨.polynomial 10,[2, 94, 88],⟨areaIndex (2,4,5),true,(8339/25000)⟩⟩,
   .regular ⟨.polynomial 14,[0],⟨areaIndex (2,3,4),false,(16661/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[87, 106, 117, 20, 66, 10, 65],⟨areaIndex (2,5,7),false,(41103/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[88, 107, 118, 21, 3, 17],⟨areaIndex (3,5,7),true,(3759/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[86, 92, 114, 116, 5, 104, 17],⟨areaIndex (2,3,8),true,(168959/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[87, 93, 115, 117, 9, 101, 14],⟨areaIndex (2,7,8),true,(64081/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[88, 94, 116, 118, 121, 98, 2],⟨areaIndex (3,7,8),true,(9627/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(9627/100000)⟩, ⟨areaIndex (2,7,8),true,(64081/500000)⟩, ⟨areaIndex (2,3,8),true,(168959/500000)⟩,
   ⟨areaIndex (3,5,7),true,(3759/31250)⟩, ⟨areaIndex (2,5,7),false,(41103/62500)⟩, ⟨areaIndex (2,3,4),false,(16661/25000)⟩,
   ⟨areaIndex (2,4,5),true,(8339/25000)⟩, ⟨areaIndex (0,3,5),true,(363217/1000000)⟩, ⟨areaIndex (0,2,3),true,(70699/200000)⟩,
   ⟨areaIndex (2,4,8),true,(3689/25000)⟩, ⟨areaIndex (0,3,8),true,(154809/1000000)⟩, ⟨areaIndex (0,2,7),true,(33499/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[5, 99, 103, 105, 24, 10, 119],⟨areaIndex (0,7,8),true,(13499/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[71, 4, 17, 106, 131, 20, 129],⟨areaIndex (0,1,7),true,(7409/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[72, 14, 103, 4, 10, 73],⟨areaIndex (0,2,8),true,(4381/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[7, 97, 4, 104, 23, 6],⟨areaIndex (3,5,8),true,(115443/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 98],⟨areaIndex (1,3,5),true,(17403/25000)⟩⟩, .regular ⟨.polynomial 16,[5, 99],⟨areaIndex (2,3,5),true,(17403/25000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 128, 117],⟨areaIndex (0,1,3),true,(14849/40000)⟩⟩, .regular ⟨.polynomial 19,[17, 124, 3],⟨areaIndex (0,3,5),true,(90813/250000)⟩⟩,
   .regular ⟨.polynomial 27,[125, 7, 102],⟨areaIndex (0,5,7),true,(36749/125000)⟩⟩, .regular ⟨.polynomial 20,[110, 10, 103],⟨areaIndex (2,5,7),true,(157081/500000)⟩⟩,
   .regular ⟨.polynomial 21,[140, 4, 81, 126, 101],⟨areaIndex (1,2,5),true,(102867/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 122, 133, 6, 103],⟨areaIndex (3,5,7),true,(120297/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(120297/1000000)⟩, ⟨areaIndex (1,2,5),true,(102867/1000000)⟩, ⟨areaIndex (2,5,7),true,(157081/500000)⟩,
   ⟨areaIndex (0,5,7),true,(36749/125000)⟩, ⟨areaIndex (0,3,5),true,(90813/250000)⟩, ⟨areaIndex (0,1,3),true,(14849/40000)⟩,
   ⟨areaIndex (2,3,5),true,(17403/25000)⟩, ⟨areaIndex (1,3,5),true,(17403/25000)⟩, ⟨areaIndex (3,5,8),true,(115443/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(4381/31250)⟩, ⟨areaIndex (0,1,7),true,(7409/40000)⟩, ⟨areaIndex (0,7,8),true,(13499/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 28,[20, 112, 4, 119, 82],⟨areaIndex (0,3,4),true,(9249/62500)⟩⟩, .regular ⟨.polynomial 2,[7, 107, 114, 1, 17],⟨areaIndex (3,5,8),true,(28863/250000)⟩⟩,
   .regular ⟨.polynomial 5,[85, 125, 4, 7, 5, 130, 101],⟨areaIndex (0,2,7),true,(171599/1000000)⟩⟩, .regular ⟨.polynomial 26,[2, 116, 38, 86, 134, 9, 84],⟨areaIndex (0,3,8),true,(38761/250000)⟩⟩,
   .regular ⟨.polynomial 6,[24, 111, 10, 135, 87, 39, 106],⟨areaIndex (2,4,8),true,(74363/500000)⟩⟩, .regular ⟨.polynomial 8,[2, 139, 122],⟨areaIndex (0,2,3),true,(357599/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 135, 4],⟨areaIndex (0,3,5),true,(45437/125000)⟩⟩, .regular ⟨.polynomial 10,[2, 120, 114],⟨areaIndex (2,4,5),true,(167363/500000)⟩⟩,
   .regular ⟨.polynomial 14,[0],⟨areaIndex (2,3,4),false,(332637/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[113, 132, 143, 19, 92, 10, 91],⟨areaIndex (2,5,7),false,(657647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[114, 133, 144, 20, 3, 17],⟨areaIndex (3,5,7),true,(4813/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[113, 9, 140, 7, 153, 139, 12],⟨areaIndex (1,2,8),true,(47369/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(47369/500000)⟩, ⟨areaIndex (3,5,7),true,(4813/40000)⟩, ⟨areaIndex (2,5,7),false,(657647/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(332637/500000)⟩, ⟨areaIndex (2,4,5),true,(167363/500000)⟩, ⟨areaIndex (0,3,5),true,(45437/125000)⟩,
   ⟨areaIndex (0,2,3),true,(357599/1000000)⟩, ⟨areaIndex (2,4,8),true,(74363/500000)⟩, ⟨areaIndex (0,3,8),true,(38761/250000)⟩,
   ⟨areaIndex (0,2,7),true,(171599/1000000)⟩, ⟨areaIndex (3,5,8),true,(28863/250000)⟩, ⟨areaIndex (0,3,4),true,(9249/62500)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[113, 119, 141, 143, 6, 131, 18],⟨areaIndex (2,3,8),true,(21151/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[114, 120, 142, 144, 10, 128, 15],⟨areaIndex (2,7,8),true,(128929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[115, 121, 143, 145, 148, 125, 3],⟨areaIndex (3,7,8),true,(3851/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[6, 126, 130, 132, 24, 11, 146],⟨areaIndex (0,7,8),true,(10827/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[98, 5, 18, 133, 158, 21, 156],⟨areaIndex (0,1,7),true,(18937/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[99, 15, 130, 4, 11, 100],⟨areaIndex (0,2,8),true,(70383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[100, 16, 131, 5, 114, 102],⟨areaIndex (3,8,9),false,(133831/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[9, 125, 5, 132, 25, 8],⟨areaIndex (3,5,8),true,(1804/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[1, 125, 128, 5, 148, 8, 146],⟨areaIndex (1,2,7),true,(93241/1000000)⟩⟩, .regular ⟨.polynomial 15,[6, 127],⟨areaIndex (1,3,5),true,(5569/8000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 128],⟨areaIndex (2,3,5),true,(5569/8000)⟩⟩, .regular ⟨.polynomial 17,[6, 157, 146],⟨areaIndex (0,1,3),true,(37537/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(37537/100000)⟩, ⟨areaIndex (2,3,5),true,(5569/8000)⟩, ⟨areaIndex (1,3,5),true,(5569/8000)⟩,
   ⟨areaIndex (1,2,7),true,(93241/1000000)⟩, ⟨areaIndex (3,5,8),true,(1804/15625)⟩, ⟨areaIndex (3,8,9),false,(133831/200000)⟩,
   ⟨areaIndex (0,2,8),true,(70383/500000)⟩, ⟨areaIndex (0,1,7),true,(18937/100000)⟩, ⟨areaIndex (0,7,8),true,(10827/100000)⟩,
   ⟨areaIndex (3,7,8),true,(3851/40000)⟩, ⟨areaIndex (2,7,8),true,(128929/1000000)⟩, ⟨areaIndex (2,3,8),true,(21151/62500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 19,[20, 153, 4],⟨areaIndex (0,3,5),true,(727/2000)⟩⟩, .regular ⟨.polynomial 27,[154, 9, 131],⟨areaIndex (0,5,7),true,(29427/100000)⟩⟩,
   .regular ⟨.polynomial 20,[139, 12, 132],⟨areaIndex (2,5,7),true,(314929/1000000)⟩⟩, .regular ⟨.polynomial 29,[28, 143, 153, 4, 127],⟨areaIndex (2,5,9),true,(107069/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[22, 140, 3, 147, 110],⟨areaIndex (0,3,4),true,(74241/500000)⟩⟩, .regular ⟨.polynomial 5,[112, 152, 2, 5, 3, 157, 128],⟨areaIndex (0,2,7),true,(173231/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[1, 143, 65, 113, 161, 7, 111],⟨areaIndex (0,3,8),true,(155109/1000000)⟩⟩, .regular ⟨.polynomial 6,[25, 138, 8, 162, 114, 66, 133],⟨areaIndex (2,4,8),true,(3729/25000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 166, 149],⟨areaIndex (0,2,3),true,(359231/1000000)⟩⟩, .regular ⟨.polynomial 9,[2, 162, 13],⟨areaIndex (0,3,5),true,(72713/200000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 147, 141],⟨areaIndex (2,4,5),true,(8379/25000)⟩⟩, .regular ⟨.polynomial 14,[0],⟨areaIndex (2,3,4),false,(16621/25000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(16621/25000)⟩, ⟨areaIndex (2,4,5),true,(8379/25000)⟩, ⟨areaIndex (0,3,5),true,(72713/200000)⟩,
   ⟨areaIndex (0,2,3),true,(359231/1000000)⟩, ⟨areaIndex (2,4,8),true,(3729/25000)⟩, ⟨areaIndex (0,3,8),true,(155109/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(173231/1000000)⟩, ⟨areaIndex (0,3,4),true,(74241/500000)⟩, ⟨areaIndex (2,5,9),true,(107069/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(314929/1000000)⟩, ⟨areaIndex (0,5,7),true,(29427/100000)⟩, ⟨areaIndex (0,3,5),true,(727/2000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[140, 159, 170, 19, 2, 14],⟨areaIndex (3,5,7),true,(120333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[138, 144, 166, 168, 4, 156, 14],⟨areaIndex (2,3,8),true,(84653/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[139, 145, 167, 169, 8, 153, 11],⟨areaIndex (2,7,8),true,(2019/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[140, 146, 168, 170, 173, 150, 2],⟨areaIndex (3,7,8),true,(24069/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[4, 151, 155, 157, 22, 9, 171],⟨areaIndex (0,7,8),true,(108369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[123, 4, 14, 158, 183, 17, 181],⟨areaIndex (0,1,7),true,(47761/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[124, 22, 155, 4, 9, 125],⟨areaIndex (0,2,8),true,(140993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[33, 149, 4, 156, 20, 6],⟨areaIndex (3,5,8),true,(115457/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 150],⟨areaIndex (1,3,5),true,(348063/500000)⟩⟩, .regular ⟨.polynomial 16,[5, 151],⟨areaIndex (2,3,5),true,(348063/500000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 180, 169],⟨areaIndex (0,1,3),true,(94261/250000)⟩⟩, .regular ⟨.polynomial 19,[16, 176, 3],⟨areaIndex (0,3,5),true,(181783/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(181783/500000)⟩, ⟨areaIndex (0,1,3),true,(94261/250000)⟩, ⟨areaIndex (2,3,5),true,(348063/500000)⟩,
   ⟨areaIndex (1,3,5),true,(348063/500000)⟩, ⟨areaIndex (3,5,8),true,(115457/1000000)⟩, ⟨areaIndex (0,2,8),true,(140993/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(47761/250000)⟩, ⟨areaIndex (0,7,8),true,(108369/1000000)⟩, ⟨areaIndex (3,7,8),true,(24069/250000)⟩,
   ⟨areaIndex (2,7,8),true,(2019/15625)⟩, ⟨areaIndex (2,3,8),true,(84653/250000)⟩, ⟨areaIndex (3,5,7),true,(120333/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 27,[177, 7, 154],⟨areaIndex (0,5,7),true,(294369/1000000)⟩⟩, .regular ⟨.polynomial 20,[162, 10, 155],⟨areaIndex (2,5,7),true,(19701/62500)⟩⟩,
   .regular ⟨.polynomial 30,[10, 158, 155],⟨areaIndex (3,8,9),true,(70569/250000)⟩⟩, .regular ⟨.polynomial 1,[3, 174, 185, 6, 155],⟨areaIndex (3,5,7),true,(60167/500000)⟩⟩,
   .regular ⟨.polynomial 28,[19, 164, 4, 171, 134],⟨areaIndex (0,3,4),true,(148669/1000000)⟩⟩, .regular ⟨.polynomial 2,[7, 159, 166, 1, 43],⟨areaIndex (3,5,8),true,(57729/500000)⟩⟩,
   .regular ⟨.polynomial 5,[137, 177, 4, 7, 5, 182, 153],⟨areaIndex (0,2,7),true,(86941/500000)⟩⟩, .regular ⟨.polynomial 26,[2, 168, 90, 138, 186, 9, 136],⟨areaIndex (0,3,8),true,(155133/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[23, 163, 10, 187, 139, 91, 158],⟨areaIndex (2,4,8),true,(37333/250000)⟩⟩, .regular ⟨.polynomial 8,[2, 191, 174],⟨areaIndex (0,2,3),true,(179941/500000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 187, 4],⟨areaIndex (0,3,5),true,(363591/1000000)⟩⟩, .regular ⟨.polynomial 10,[2, 172, 166],⟨areaIndex (2,4,5),true,(83833/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(83833/250000)⟩, ⟨areaIndex (0,3,5),true,(363591/1000000)⟩, ⟨areaIndex (0,2,3),true,(179941/500000)⟩,
   ⟨areaIndex (2,4,8),true,(37333/250000)⟩, ⟨areaIndex (0,3,8),true,(155133/1000000)⟩, ⟨areaIndex (0,2,7),true,(86941/500000)⟩,
   ⟨areaIndex (3,5,8),true,(57729/500000)⟩, ⟨areaIndex (0,3,4),true,(148669/1000000)⟩, ⟨areaIndex (3,5,7),true,(60167/500000)⟩,
   ⟨areaIndex (3,8,9),true,(70569/250000)⟩, ⟨areaIndex (2,5,7),true,(19701/62500)⟩, ⟨areaIndex (0,5,7),true,(294369/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 14,[0],⟨areaIndex (2,3,4),false,(166167/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[165, 184, 195, 19, 2, 16],⟨areaIndex (3,5,7),true,(120337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[163, 169, 191, 193, 4, 181, 16],⟨areaIndex (2,3,8),true,(33869/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[164, 170, 192, 194, 8, 178, 13],⟨areaIndex (2,7,8),true,(129329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[3, 175, 179, 181, 21, 8, 195],⟨areaIndex (0,7,8),true,(13551/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[147, 3, 15, 182, 207, 18, 205],⟨areaIndex (0,1,7),true,(38343/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[148, 12, 179, 3, 8, 149],⟨areaIndex (0,2,8),true,(35271/250000)⟩⟩, .regular ⟨.polynomial 17,[1, 201, 190],⟨areaIndex (0,1,3),true,(75543/200000)⟩⟩,
   .regular ⟨.polynomial 27,[197, 3, 174],⟨areaIndex (0,5,7),true,(36801/125000)⟩⟩, .regular ⟨.polynomial 20,[182, 5, 175],⟨areaIndex (2,5,7),true,(315329/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 182, 11, 189, 152],⟨areaIndex (0,3,4),true,(18593/125000)⟩⟩, .regular ⟨.polynomial 5,[154, 194, 1, 3, 2, 199, 170],⟨areaIndex (0,2,7),true,(174143/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(174143/1000000)⟩, ⟨areaIndex (0,3,4),true,(18593/125000)⟩, ⟨areaIndex (2,5,7),true,(315329/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(36801/125000)⟩, ⟨areaIndex (0,1,3),true,(75543/200000)⟩, ⟨areaIndex (0,2,8),true,(35271/250000)⟩,
   ⟨areaIndex (0,1,7),true,(38343/200000)⟩, ⟨areaIndex (0,7,8),true,(13551/125000)⟩, ⟨areaIndex (2,7,8),true,(129329/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(33869/100000)⟩, ⟨areaIndex (3,5,7),true,(120337/1000000)⟩, ⟨areaIndex (2,3,4),false,(166167/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 26,[1, 185, 107, 155, 203, 26, 153],⟨areaIndex (0,3,8),true,(155143/1000000)⟩⟩, .regular ⟨.polynomial 6,[15, 180, 27, 204, 156, 108, 175],⟨areaIndex (2,4,8),true,(149401/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 208, 191],⟨areaIndex (0,2,3),true,(360143/1000000)⟩⟩, .regular ⟨.polynomial 9,[2, 204, 21],⟨areaIndex (0,3,5),true,(363601/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 189, 183],⟨areaIndex (2,4,5),true,(335401/1000000)⟩⟩, .regular ⟨.polynomial 14,[0],⟨areaIndex (2,3,4),false,(664599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[182, 201, 212, 12, 2, 33],⟨areaIndex (3,5,7),true,(60169/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[180, 186, 208, 210, 4, 198, 33],⟨areaIndex (2,3,8),true,(169361/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[181, 187, 209, 211, 8, 195, 10],⟨areaIndex (2,7,8),true,(129373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[3, 192, 196, 198, 14, 8, 212],⟨areaIndex (0,7,8),true,(13553/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[164, 3, 12, 199, 224, 14, 222],⟨areaIndex (0,1,7),true,(11999/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[165, 29, 196, 3, 8, 166],⟨areaIndex (0,2,8),true,(441/3125)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(441/3125)⟩, ⟨areaIndex (0,1,7),true,(11999/62500)⟩, ⟨areaIndex (0,7,8),true,(13553/125000)⟩,
   ⟨areaIndex (2,7,8),true,(129373/1000000)⟩, ⟨areaIndex (2,3,8),true,(169361/500000)⟩, ⟨areaIndex (3,5,7),true,(60169/500000)⟩,
   ⟨areaIndex (2,3,4),false,(664599/1000000)⟩, ⟨areaIndex (2,4,5),true,(335401/1000000)⟩, ⟨areaIndex (0,3,5),true,(363601/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(360143/1000000)⟩, ⟨areaIndex (2,4,8),true,(149401/1000000)⟩, ⟨areaIndex (0,3,8),true,(155143/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 17,[1, 218, 207],⟨areaIndex (0,1,3),true,(5906/15625)⟩⟩, .regular ⟨.polynomial 27,[214, 3, 191],⟨areaIndex (0,5,7),true,(36803/125000)⟩⟩,
   .regular ⟨.polynomial 20,[199, 5, 192],⟨areaIndex (2,5,7),true,(315373/1000000)⟩⟩, .regular ⟨.polynomial 28,[12, 199, 11, 206, 169],⟨areaIndex (0,3,4),true,(148773/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[171, 211, 1, 3, 2, 216, 187],⟨areaIndex (0,2,7),true,(174247/1000000)⟩⟩, .regular ⟨.polynomial 26,[1, 202, 124, 172, 220, 43, 170],⟨areaIndex (0,3,8),true,(77573/500000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 62, 39, 173, 223, 203, 172],⟨areaIndex (0,8,9),true,(16719/125000)⟩⟩, .regular ⟨.polynomial 6,[16, 198, 45, 222, 174, 126, 193],⟨areaIndex (2,4,8),true,(149429/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 226, 209],⟨areaIndex (0,2,3),true,(360247/1000000)⟩⟩, .regular ⟨.polynomial 9,[3, 222, 39],⟨areaIndex (0,3,5),true,(90901/250000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 207, 201],⟨areaIndex (2,4,5),true,(335429/1000000)⟩⟩, .regular ⟨.polynomial 14,[0],⟨areaIndex (2,3,4),false,(664571/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(664571/1000000)⟩, ⟨areaIndex (2,4,5),true,(335429/1000000)⟩, ⟨areaIndex (0,3,5),true,(90901/250000)⟩,
   ⟨areaIndex (0,2,3),true,(360247/1000000)⟩, ⟨areaIndex (2,4,8),true,(149429/1000000)⟩, ⟨areaIndex (0,8,9),true,(16719/125000)⟩,
   ⟨areaIndex (0,3,8),true,(77573/500000)⟩, ⟨areaIndex (0,2,7),true,(174247/1000000)⟩, ⟨areaIndex (0,3,4),true,(148773/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(315373/1000000)⟩, ⟨areaIndex (0,5,7),true,(36803/125000)⟩, ⟨areaIndex (0,1,3),true,(5906/15625)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[197, 203, 225, 227, 3, 215, 50],⟨areaIndex (2,3,8),true,(169367/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[198, 204, 226, 228, 8, 212, 10],⟨areaIndex (2,7,8),true,(129391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[2, 209, 213, 215, 14, 8, 229],⟨areaIndex (0,7,8),true,(10843/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[181, 20, 12, 216, 241, 14, 239],⟨areaIndex (0,1,7),true,(192091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[182, 46, 213, 3, 7, 183],⟨areaIndex (0,2,8),true,(28227/200000)⟩⟩, .regular ⟨.polynomial 17,[1, 235, 224],⟨areaIndex (0,1,3),true,(378091/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[231, 3, 208],⟨areaIndex (0,5,7),true,(29443/100000)⟩⟩, .regular ⟨.polynomial 20,[216, 5, 209],⟨areaIndex (2,5,7),true,(315391/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 216, 10, 223, 186],⟨areaIndex (0,3,4),true,(29757/200000)⟩⟩, .regular ⟨.polynomial 5,[188, 228, 1, 3, 2, 233, 204],⟨areaIndex (0,2,7),true,(10893/62500)⟩⟩,
   .regular ⟨.polynomial 26,[1, 219, 141, 189, 237, 60, 187],⟨areaIndex (0,3,8),true,(38787/250000)⟩⟩, .regular ⟨.polynomial 6,[14, 214, 61, 238, 190, 142, 209],⟨areaIndex (2,4,8),true,(467/3125)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(467/3125)⟩, ⟨areaIndex (0,3,8),true,(38787/250000)⟩, ⟨areaIndex (0,2,7),true,(10893/62500)⟩,
   ⟨areaIndex (0,3,4),true,(29757/200000)⟩, ⟨areaIndex (2,5,7),true,(315391/1000000)⟩, ⟨areaIndex (0,5,7),true,(29443/100000)⟩,
   ⟨areaIndex (0,1,3),true,(378091/1000000)⟩, ⟨areaIndex (0,2,8),true,(28227/200000)⟩, ⟨areaIndex (0,1,7),true,(192091/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(10843/100000)⟩, ⟨areaIndex (2,7,8),true,(129391/1000000)⟩, ⟨areaIndex (2,3,8),true,(169367/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 8,[2, 242, 225],⟨areaIndex (0,2,3),true,(11259/31250)⟩⟩, .regular ⟨.polynomial 9,[2, 238, 55],⟨areaIndex (0,3,5),true,(181803/500000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 223, 217],⟨areaIndex (2,4,5),true,(4193/12500)⟩⟩, .regular ⟨.polynomial 14,[0],⟨areaIndex (2,3,4),false,(8307/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[0, 223, 227, 229, 11, 5, 243],⟨areaIndex (0,7,8),true,(108433/1000000)⟩⟩, .regular ⟨.polynomial 27,[242, 0, 219],⟨areaIndex (0,5,7),true,(294433/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 226, 4, 233, 196],⟨areaIndex (0,3,4),true,(14879/100000)⟩⟩, .regular ⟨.polynomial 26,[0, 228, 150, 198, 246, 69, 196],⟨areaIndex (0,3,8),true,(155149/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[0, 245, 62],⟨areaIndex (0,3,5),true,(363607/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(363607/1000000)⟩, ⟨areaIndex (0,3,8),true,(155149/1000000)⟩, ⟨areaIndex (0,3,4),true,(14879/100000)⟩,
   ⟨areaIndex (0,5,7),true,(294433/1000000)⟩, ⟨areaIndex (0,7,8),true,(108433/1000000)⟩, ⟨areaIndex (2,3,4),false,(8307/12500)⟩,
   ⟨areaIndex (2,4,5),true,(4193/12500)⟩, ⟨areaIndex (0,3,5),true,(181803/500000)⟩, ⟨areaIndex (0,2,3),true,(11259/31250)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(363607/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(155149/1000000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(294433/1000000)⟩, ⟨areaIndex (0,8,9),true,(16719/125000)⟩, ⟨areaIndex (1,2,7),true,(93241/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(60169/500000)⟩, ⟨areaIndex (3,5,8),true,(57729/500000)⟩,
   ⟨areaIndex (3,8,9),true,(70569/250000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state17.contains) = true := by decide +kernel
  intro e he
  exact hb18 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpppmStage0
