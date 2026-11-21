module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(636393/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((79249/250000),(881577/1000000)), ((48347/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((42161/100000),(907/1000)), ((60087/500000),(394417/500000)), ((21133/200000),(641389/1000000)), ((10339/31250),(27277/31250)), ((71/100),(1)), ((119863/1000000),(295687/500000))]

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
  [⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(169472157/250000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,3),false,(874953907239/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(796012433199/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(84248959857/250000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (169472157/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (874953907239/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (796012433199/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (84248959857/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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

def relation6 : Relation := .affine (0,1,3,7)

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (0,2,3,7)

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (0,3,5,8)

def clause8 : Clause := [(relation8.index facts true).getD []]

def terms9 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause9 : Clause := [(terms9.index facts).getD []]

theorem clause9_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause9).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms10 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms11 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation15 : Relation := .fan (0,1,3) 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (0,2,3) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (0,3,5) 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (2,5,7) 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨2,0,3,5,8⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 5 0 1 3 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 5 0 3 4 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 4 8 0 2 3 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,4,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,5,7) 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (3,8,9) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27]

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
   clause9_holds S hbox hs,
   clause10_holds S hs,
   clause11_holds S hs,
   clause12_holds S hs,
   clause13_holds S hs,
   clause14_holds S hs,
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 19, 13],⟨areaIndex (2,5,7),false,(194851/250000)⟩⟩, .regular ⟨.polynomial 1,[37, 26, 36, 27, 9],⟨areaIndex (3,5,7),true,(113677/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[22, 12, 18, 0, 1],⟨areaIndex (3,5,8),true,(96373/1000000)⟩⟩, .regular ⟨.polynomial 3,[1, 46, 20, 45, 22, 44, 4],⟨areaIndex (0,1,7),true,(5027/50000)⟩⟩,
   .regular ⟨.polynomial 4,[31, 35, 19, 44, 30, 37, 7],⟨areaIndex (0,3,8),true,(22491/200000)⟩⟩, .regular ⟨.polynomial 5,[43, 30, 22, 47, 37, 35, 9],⟨areaIndex (0,2,7),true,(113553/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 41, 31],⟨areaIndex (0,1,3),true,(14327/50000)⟩⟩, .regular ⟨.polynomial 7,[1, 42, 26],⟨areaIndex (0,2,3),true,(299553/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 39, 5],⟨areaIndex (0,3,5),true,(75457/250000)⟩⟩, .regular ⟨.polynomial 9,[24],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[44],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 11,[26],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(75457/250000)⟩, ⟨areaIndex (0,2,3),true,(299553/1000000)⟩, ⟨areaIndex (0,1,3),true,(14327/50000)⟩,
   ⟨areaIndex (0,2,7),true,(113553/1000000)⟩, ⟨areaIndex (0,3,8),true,(22491/200000)⟩, ⟨areaIndex (0,1,7),true,(5027/50000)⟩,
   ⟨areaIndex (3,5,8),true,(96373/1000000)⟩, ⟨areaIndex (3,5,7),true,(113677/1000000)⟩, ⟨areaIndex (2,5,7),false,(194851/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[33],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[21, 38, 48, 9, 54, 17],⟨areaIndex (1,5,7),false,(373969/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[22, 39, 49, 10, 3, 43, 2],⟨areaIndex (2,5,7),false,(130321/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[23, 40, 50, 11, 6, 41],⟨areaIndex (3,5,7),true,(14543/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[21, 27, 47, 49, 12, 40, 39],⟨areaIndex (1,7,8),true,(116197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[22, 28, 48, 50, 9, 38, 37],⟨areaIndex (2,3,8),true,(66241/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[23, 29, 49, 51, 12, 36, 35],⟨areaIndex (2,7,8),true,(117757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[24, 30, 50, 52, 54, 33, 3],⟨areaIndex (3,7,8),true,(95797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,5, false⟩,[6, 30, 3, 42, 46, 4],⟨areaIndex (3,5,8),true,(100759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[23, 35, 39, 40, 10, 12, 55],⟨areaIndex (0,5,7),true,(282131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 6, 39, 41, 65, 15, 63],⟨areaIndex (0,1,7),true,(76267/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[11, 2, 39, 5, 15, 12],⟨areaIndex (0,2,8),true,(33149/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(33149/250000)⟩, ⟨areaIndex (0,1,7),true,(76267/500000)⟩, ⟨areaIndex (0,5,7),true,(282131/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(100759/1000000)⟩, ⟨areaIndex (3,7,8),true,(95797/1000000)⟩, ⟨areaIndex (2,7,8),true,(117757/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(66241/200000)⟩, ⟨areaIndex (1,7,8),true,(116197/1000000)⟩, ⟨areaIndex (3,5,7),true,(14543/125000)⟩,
   ⟨areaIndex (2,5,7),false,(130321/200000)⟩, ⟨areaIndex (1,5,7),false,(373969/500000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[12, 3, 40, 6, 24, 14],⟨areaIndex (3,8,9),false,(673899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[10, 35, 6, 41, 46, 40, 39],⟨areaIndex (3,4,8),true,(59773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[11, 36, 7, 42, 46, 10],⟨areaIndex (3,5,8),true,(23131/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[2, 36, 39, 7, 19, 3, 64],⟨areaIndex (0,2,7),true,(126969/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 38],⟨areaIndex (1,3,5),true,(695647/1000000)⟩⟩, .regular ⟨.polynomial 14,[9, 39],⟨areaIndex (2,3,5),true,(695647/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 65, 55],⟨areaIndex (0,1,3),true,(169267/500000)⟩⟩, .regular ⟨.polynomial 16,[3, 66, 50],⟨areaIndex (0,2,3),true,(312969/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[27, 63, 5],⟨areaIndex (0,3,5),true,(32111/100000)⟩⟩, .regular ⟨.polynomial 18,[49, 14, 43],⟨areaIndex (2,5,7),true,(303757/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[77, 4, 23, 64, 41],⟨areaIndex (1,2,5),true,(25899/250000)⟩⟩, .regular ⟨.polynomial 20,[3, 51, 24, 17, 23],⟨areaIndex (0,2,8),true,(133971/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(133971/1000000)⟩, ⟨areaIndex (1,2,5),true,(25899/250000)⟩, ⟨areaIndex (2,5,7),true,(303757/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(32111/100000)⟩, ⟨areaIndex (0,2,3),true,(312969/1000000)⟩, ⟨areaIndex (0,1,3),true,(169267/500000)⟩,
   ⟨areaIndex (2,3,5),true,(695647/1000000)⟩, ⟨areaIndex (1,3,5),true,(695647/1000000)⟩, ⟨areaIndex (0,2,7),true,(126969/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(23131/200000)⟩, ⟨areaIndex (3,4,8),true,(59773/500000)⟩, ⟨areaIndex (3,8,9),false,(673899/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 1,[3, 61, 71, 7, 44],⟨areaIndex (3,5,7),true,(11879/100000)⟩⟩, .regular ⟨.polynomial 21,[76, 52, 71, 58, 24],⟨areaIndex (0,3,4),true,(15143/100000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 48, 54, 1, 23],⟨areaIndex (3,5,8),true,(1453/12500)⟩⟩, .regular ⟨.polynomial 5,[28, 64, 5, 8, 17, 69, 43],⟨areaIndex (0,2,7),true,(39139/250000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 6, 65, 29, 75, 5, 28],⟨areaIndex (0,1,7),true,(30521/200000)⟩⟩, .regular ⟨.polynomial 23,[3, 57, 15, 30, 74, 11, 28],⟨areaIndex (0,3,8),true,(77761/500000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 53, 12, 75, 31, 16, 48],⟨areaIndex (2,4,8),true,(144471/1000000)⟩⟩, .regular ⟨.polynomial 6,[2, 78, 68],⟨areaIndex (0,1,3),true,(67721/200000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 79, 63],⟨areaIndex (0,2,3),true,(85639/250000)⟩⟩, .regular ⟨.polynomial 8,[3, 76, 6],⟨areaIndex (0,3,5),true,(182381/500000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 62, 57],⟨areaIndex (2,4,5),true,(330471/1000000)⟩⟩, .regular ⟨.polynomial 12,[0],⟨areaIndex (2,3,4),false,(669529/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(669529/1000000)⟩, ⟨areaIndex (2,4,5),true,(330471/1000000)⟩, ⟨areaIndex (0,3,5),true,(182381/500000)⟩,
   ⟨areaIndex (0,2,3),true,(85639/250000)⟩, ⟨areaIndex (0,1,3),true,(67721/200000)⟩, ⟨areaIndex (2,4,8),true,(144471/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(77761/500000)⟩, ⟨areaIndex (0,1,7),true,(30521/200000)⟩, ⟨areaIndex (0,2,7),true,(39139/250000)⟩,
   ⟨areaIndex (3,5,8),true,(1453/12500)⟩, ⟨areaIndex (0,3,4),true,(15143/100000)⟩, ⟨areaIndex (3,5,7),true,(11879/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[56, 73, 83, 7, 37, 13, 36],⟨areaIndex (2,5,7),false,(650367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[57, 74, 84, 8, 3, 20],⟨areaIndex (3,5,7),true,(12389/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[55, 61, 81, 83, 5, 71, 20],⟨areaIndex (2,3,8),true,(84139/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[56, 62, 82, 84, 11, 69, 17],⟨areaIndex (2,7,8),true,(125879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[57, 63, 83, 85, 87, 66, 2],⟨areaIndex (3,7,8),true,(48351/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[5, 67, 71, 72, 17, 11, 86],⟨areaIndex (0,7,8),true,(859/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[42, 4, 20, 73, 97, 10, 95],⟨areaIndex (0,1,7),true,(175253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[43, 16, 71, 4, 10, 44],⟨areaIndex (0,2,8),true,(138651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[7, 66, 4, 72, 77, 71, 70],⟨areaIndex (3,4,8),true,(119597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[8, 67, 5, 73, 27, 7],⟨areaIndex (3,5,8),true,(11719/100000)⟩⟩,
   .regular ⟨.polynomial 13,[5, 68],⟨areaIndex (1,3,5),true,(87069/125000)⟩⟩, .regular ⟨.polynomial 14,[6, 69],⟨areaIndex (2,3,5),true,(87069/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(87069/125000)⟩, ⟨areaIndex (1,3,5),true,(87069/125000)⟩, ⟨areaIndex (3,5,8),true,(11719/100000)⟩,
   ⟨areaIndex (3,4,8),true,(119597/1000000)⟩, ⟨areaIndex (0,2,8),true,(138651/1000000)⟩, ⟨areaIndex (0,1,7),true,(175253/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(859/8000)⟩, ⟨areaIndex (3,7,8),true,(48351/500000)⟩, ⟨areaIndex (2,7,8),true,(125879/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(84139/250000)⟩, ⟨areaIndex (3,5,7),true,(12389/100000)⟩, ⟨areaIndex (2,5,7),false,(650367/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 15,[5, 95, 85],⟨areaIndex (0,1,3),true,(361253/1000000)⟩⟩, .regular ⟨.polynomial 17,[19, 92, 3],⟨areaIndex (0,3,5),true,(22857/62500)⟩⟩,
   .regular ⟨.polynomial 26,[93, 8, 72],⟨areaIndex (0,5,7),true,(2347/8000)⟩⟩, .regular ⟨.polynomial 18,[79, 11, 73],⟨areaIndex (2,5,7),true,(311879/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[107, 4, 53, 94, 71],⟨areaIndex (1,2,5),true,(25923/250000)⟩⟩, .regular ⟨.polynomial 1,[3, 90, 100, 6, 73],⟨areaIndex (3,5,7),true,(62053/500000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 76, 82, 0, 17],⟨areaIndex (3,5,8),true,(2347/20000)⟩⟩, .regular ⟨.polynomial 5,[56, 92, 3, 6, 4, 97, 71],⟨areaIndex (0,2,7),true,(33509/200000)⟩⟩,
   .regular ⟨.polynomial 23,[30, 84, 11, 57, 101, 8, 55],⟨areaIndex (0,3,8),true,(77829/500000)⟩⟩, .regular ⟨.polynomial 24,[24, 80, 9, 102, 58, 12, 75],⟨areaIndex (2,4,8),true,(147709/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 101, 3],⟨areaIndex (0,3,5),true,(45751/125000)⟩⟩, .regular ⟨.polynomial 25,[1, 87, 82],⟨areaIndex (2,4,5),true,(333709/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(333709/1000000)⟩, ⟨areaIndex (0,3,5),true,(45751/125000)⟩, ⟨areaIndex (2,4,8),true,(147709/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(77829/500000)⟩, ⟨areaIndex (0,2,7),true,(33509/200000)⟩, ⟨areaIndex (3,5,8),true,(2347/20000)⟩,
   ⟨areaIndex (3,5,7),true,(62053/500000)⟩, ⟨areaIndex (1,2,5),true,(25923/250000)⟩, ⟨areaIndex (2,5,7),true,(311879/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(2347/8000)⟩, ⟨areaIndex (0,3,5),true,(22857/62500)⟩, ⟨areaIndex (0,1,3),true,(361253/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 12,[0],⟨areaIndex (2,3,4),false,(666291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[81, 98, 108, 18, 62, 8, 61],⟨areaIndex (2,5,7),false,(162589/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[82, 99, 109, 19, 3, 15],⟨areaIndex (3,5,7),true,(124141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[80, 86, 106, 108, 7, 93, 11],⟨areaIndex (2,7,8),true,(128169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[81, 87, 107, 109, 111, 90, 1],⟨areaIndex (3,7,8),true,(24183/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[4, 91, 95, 96, 21, 8, 110],⟨areaIndex (0,7,8),true,(108117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[66, 3, 14, 97, 121, 17, 119],⟨areaIndex (0,1,7),true,(4631/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 89, 3, 95, 19, 4],⟨areaIndex (3,5,8),true,(117357/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[3, 90],⟨areaIndex (1,3,5),true,(348291/500000)⟩⟩, .regular ⟨.polynomial 14,[4, 91],⟨areaIndex (2,3,5),true,(348291/500000)⟩⟩,
   .regular ⟨.polynomial 15,[3, 117, 107],⟨areaIndex (0,1,3),true,(9281/25000)⟩⟩, .regular ⟨.polynomial 17,[14, 114, 3],⟨areaIndex (0,3,5),true,(73203/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(73203/200000)⟩, ⟨areaIndex (0,1,3),true,(9281/25000)⟩, ⟨areaIndex (2,3,5),true,(348291/500000)⟩,
   ⟨areaIndex (1,3,5),true,(348291/500000)⟩, ⟨areaIndex (3,5,8),true,(117357/1000000)⟩, ⟨areaIndex (0,1,7),true,(4631/25000)⟩,
   ⟨areaIndex (0,7,8),true,(108117/1000000)⟩, ⟨areaIndex (3,7,8),true,(24183/250000)⟩, ⟨areaIndex (2,7,8),true,(128169/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(124141/1000000)⟩, ⟨areaIndex (2,5,7),false,(162589/250000)⟩, ⟨areaIndex (2,3,4),false,(666291/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 26,[115, 6, 94],⟨areaIndex (0,5,7),true,(294117/1000000)⟩⟩, .regular ⟨.polynomial 18,[101, 9, 95],⟨areaIndex (2,5,7),true,(314169/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[129, 4, 75, 116, 93],⟨areaIndex (1,2,5),true,(20739/200000)⟩⟩, .regular ⟨.polynomial 1,[3, 112, 122, 6, 95],⟨areaIndex (3,5,7),true,(24829/200000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 98, 104, 0, 14],⟨areaIndex (3,5,8),true,(58681/500000)⟩⟩, .regular ⟨.polynomial 5,[78, 114, 3, 6, 4, 119, 93],⟨areaIndex (0,2,7),true,(85809/500000)⟩⟩,
   .regular ⟨.polynomial 23,[52, 106, 33, 79, 123, 8, 77],⟨areaIndex (0,3,8),true,(77831/500000)⟩⟩, .regular ⟨.polynomial 7,[1, 126, 110],⟨areaIndex (0,2,3),true,(178809/500000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 123, 3],⟨areaIndex (0,3,5),true,(45753/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[101, 118, 128, 14, 82, 6, 81],⟨areaIndex (2,5,7),false,(130071/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[102, 119, 129, 15, 1, 13],⟨areaIndex (3,5,7),true,(62073/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[101, 6, 126, 4, 138, 125, 8],⟨areaIndex (1,2,8),true,(94891/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(94891/1000000)⟩, ⟨areaIndex (3,5,7),true,(62073/500000)⟩, ⟨areaIndex (2,5,7),false,(130071/200000)⟩,
   ⟨areaIndex (0,3,5),true,(45753/125000)⟩, ⟨areaIndex (0,2,3),true,(178809/500000)⟩, ⟨areaIndex (0,3,8),true,(77831/500000)⟩,
   ⟨areaIndex (0,2,7),true,(85809/500000)⟩, ⟨areaIndex (3,5,8),true,(58681/500000)⟩, ⟨areaIndex (3,5,7),true,(24829/200000)⟩,
   ⟨areaIndex (1,2,5),true,(20739/200000)⟩, ⟨areaIndex (2,5,7),true,(314169/1000000)⟩, ⟨areaIndex (0,5,7),true,(294117/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[101, 107, 127, 129, 4, 117, 14],⟨areaIndex (2,3,8),true,(169237/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[102, 108, 128, 130, 7, 115, 11],⟨areaIndex (2,7,8),true,(32233/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[103, 109, 129, 131, 133, 112, 3],⟨areaIndex (3,7,8),true,(96733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[87, 10, 115, 2, 99, 89],⟨areaIndex (3,8,9),false,(668539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[6, 110, 2, 116, 18, 5],⟨areaIndex (3,5,8),true,(117363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[1, 110, 113, 2, 131, 5, 129],⟨areaIndex (1,2,7),true,(93263/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 133, 1],⟨areaIndex (0,3,5),true,(14641/40000)⟩⟩, .regular ⟨.polynomial 27,[4, 115, 112],⟨areaIndex (3,8,9),true,(282733/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(282733/1000000)⟩, ⟨areaIndex (0,3,5),true,(14641/40000)⟩, ⟨areaIndex (1,2,7),true,(93263/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(117363/1000000)⟩, ⟨areaIndex (3,8,9),false,(668539/1000000)⟩, ⟨areaIndex (3,7,8),true,(96733/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(32233/250000)⟩, ⟨areaIndex (2,3,8),true,(169237/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(14641/40000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93263/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(117363/1000000)⟩, ⟨areaIndex (3,8,9),true,(282733/1000000)⟩]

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
  have hsub : exported.all (state8.contains) = true := by decide +kernel
  intro e he
  exact hb9 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpppmStage1
