module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(169177/250000)), ((21139/200000),(201211/500000)), ((45589/100000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((23469/62500),(881851/1000000)), ((10603/62500),(683183/1000000)), ((21133/200000),(645551/1000000)), ((264237/1000000),(856579/1000000)), ((71/100),(1)), ((119863/1000000),(297513/500000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(73741729787/100000000000)⟩, ⟨areaIndex (2,3,9),false,(42828911307/100000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,1,3),false,(96172820903/125000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (73741729787/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (42828911307/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (96172820903/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .six 4 8 1 2 3 5

def clause3 : Clause := [(relation3.index facts true).getD []]

def terms4 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause4 : Clause := [(terms4.index facts).getD []]

theorem clause4_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause4).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms4 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms4,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms5 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause5 : Clause := [(terms5.index facts).getD []]

theorem clause5_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause5).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms5 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms5,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms6 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause6 : Clause := [(terms6.index facts).getD []]

theorem clause6_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause6).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms6 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms6,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms7 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause7 : Clause := [(terms7.index facts).getD []]

theorem clause7_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause7).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms7 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms7,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms8 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause8 : Clause := [(terms8.index facts).getD []]

theorem clause8_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause8).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation9 : Relation := .fan (0,1,4) 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .fan (1,2,3) 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .fan (2,5,7) 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,2,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (3,8,9) 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def terms16 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation17 : Relation := .six 0 8 1 2 3 5

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .fan (0,5,7) 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   clause4_holds S hbox hs,
   clause5_holds S hs,
   clause6_holds S hs,
   clause7_holds S hs,
   clause8_holds S hs,
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   clause16_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[34, 24, 32, 26, 7],⟨areaIndex (1,2,5),true,(53491/500000)⟩⟩, .regular ⟨.polynomial 1,[25, 19, 24, 20, 5],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩,
   .regular ⟨.polynomial 2,[21, 11, 17, 0, 2],⟨areaIndex (3,5,8),true,(21899/200000)⟩⟩, .regular ⟨.polynomial 3,[29, 13, 22, 25, 2, 15, 6],⟨areaIndex (2,4,8),true,(20287/200000)⟩⟩,
   .regular ⟨.polynomial 4,[18],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 5,[31],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 6,[20],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 7,[27],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[14, 5, 36, 38, 42, 34, 2],⟨areaIndex (1,2,8),true,(132307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[14, 20, 36, 40, 43, 35, 34],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[14, 28, 33, 0, 4, 3],⟨areaIndex (2,5,7),false,(313263/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[13, 21, 32, 33, 37, 31, 30],⟨areaIndex (2,3,8),true,(322779/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(322779/1000000)⟩, ⟨areaIndex (2,5,7),false,(313263/500000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩,
   ⟨areaIndex (1,2,8),true,(132307/1000000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,4,8),true,(20287/200000)⟩,
   ⟨areaIndex (3,5,8),true,(21899/200000)⟩, ⟨areaIndex (3,5,7),true,(34843/200000)⟩, ⟨areaIndex (1,2,5),true,(53491/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[14, 22, 33, 34, 2, 29, 28],⟨areaIndex (2,7,8),true,(114939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[15, 23, 34, 35, 36, 26, 11],⟨areaIndex (3,7,8),true,(101567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[7, 11, 29, 2, 15, 9],⟨areaIndex (3,8,9),false,(663107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[7, 25, 30, 11, 49, 48, 47],⟨areaIndex (0,1,8),true,(116991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 25, 3, 31, 36, 30, 29],⟨areaIndex (3,4,8),true,(120609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[6, 26, 4, 32, 36, 15],⟨areaIndex (3,5,8),true,(1031/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[3, 26, 29, 4, 44, 9, 43],⟨areaIndex (1,2,7),true,(124599/1000000)⟩⟩, .regular ⟨.polynomial 8,[5, 28],⟨areaIndex (2,3,5),true,(701417/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[4, 49, 42],⟨areaIndex (0,1,4),true,(302991/1000000)⟩⟩, .regular ⟨.polynomial 10,[2, 44, 39],⟨areaIndex (1,2,3),true,(310599/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[37, 9, 31],⟨areaIndex (2,5,7),true,(300939/1000000)⟩⟩, .regular ⟨.polynomial 12,[1, 0, 17, 41, 16],⟨areaIndex (1,2,7),true,(131663/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(131663/1000000)⟩, ⟨areaIndex (2,5,7),true,(300939/1000000)⟩, ⟨areaIndex (1,2,3),true,(310599/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(302991/1000000)⟩, ⟨areaIndex (2,3,5),true,(701417/1000000)⟩, ⟨areaIndex (1,2,7),true,(124599/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(1031/8000)⟩, ⟨areaIndex (3,4,8),true,(120609/1000000)⟩, ⟨areaIndex (0,1,8),true,(116991/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(663107/1000000)⟩, ⟨areaIndex (3,7,8),true,(101567/1000000)⟩, ⟨areaIndex (2,7,8),true,(114939/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 1,[48, 42, 47, 4, 28],⟨areaIndex (3,5,7),true,(175209/1000000)⟩⟩, .regular ⟨.polynomial 13,[19, 7, 49, 40, 18],⟨areaIndex (1,5,8),true,(20357/200000)⟩⟩,
   .regular ⟨.polynomial 3,[4, 36, 6, 48, 20, 9, 29],⟨areaIndex (2,4,8),true,(25807/200000)⟩⟩, .regular ⟨.polynomial 14,[3, 50, 45],⟨areaIndex (1,2,3),true,(317663/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[0],⟨areaIndex (1,2,5),true,(317663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[33, 47, 52, 5, 0, 22],⟨areaIndex (2,5,7),false,(124269/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[32, 40, 4, 52, 6, 47, 7],⟨areaIndex (2,7,8),true,(59507/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[33, 41, 5, 53, 54, 44, 6],⟨areaIndex (3,7,8),true,(12709/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[25, 7, 9, 50, 4, 3],⟨areaIndex (1,2,7),true,(137971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[25, 43, 48, 6, 67, 12, 65],⟨areaIndex (0,1,8),true,(60043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 43, 3, 49, 54, 48, 47],⟨areaIndex (3,4,8),true,(120839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 44, 4, 50, 15, 10],⟨areaIndex (3,5,8),true,(131209/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(131209/1000000)⟩, ⟨areaIndex (3,4,8),true,(120839/1000000)⟩, ⟨areaIndex (0,1,8),true,(60043/500000)⟩,
   ⟨areaIndex (1,2,7),true,(137971/1000000)⟩, ⟨areaIndex (3,7,8),true,(12709/125000)⟩, ⟨areaIndex (2,7,8),true,(59507/500000)⟩,
   ⟨areaIndex (2,5,7),false,(124269/200000)⟩, ⟨areaIndex (1,2,5),true,(317663/1000000)⟩, ⟨areaIndex (1,2,3),true,(317663/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(25807/200000)⟩, ⟨areaIndex (1,5,8),true,(20357/200000)⟩, ⟨areaIndex (3,5,7),true,(175209/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 8,[4, 45],⟨areaIndex (2,3,5),true,(350761/500000)⟩⟩, .regular ⟨.polynomial 9,[3, 66, 59],⟨areaIndex (0,1,4),true,(153043/500000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 61, 56],⟨areaIndex (1,2,3),true,(323971/1000000)⟩⟩, .regular ⟨.polynomial 11,[54, 8, 48],⟨areaIndex (2,5,7),true,(152507/500000)⟩⟩,
   .regular ⟨.polynomial 12,[1, 0, 11, 58, 33],⟨areaIndex (1,2,7),true,(141519/1000000)⟩⟩, .regular ⟨.polynomial 1,[65, 59, 64, 4, 45],⟨areaIndex (3,5,7),true,(175223/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[13, 6, 66, 57, 35],⟨areaIndex (1,5,8),true,(1689/15625)⟩⟩, .regular ⟨.polynomial 3,[4, 53, 6, 65, 14, 8, 46],⟨areaIndex (2,4,8),true,(33771/250000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 67, 62],⟨areaIndex (1,2,3),true,(327519/1000000)⟩⟩, .regular ⟨.polynomial 5,[0],⟨areaIndex (1,2,5),true,(327519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[50, 64, 69, 5, 0, 39],⟨areaIndex (2,5,7),false,(24801/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[49, 57, 4, 69, 6, 64, 7],⟨areaIndex (2,7,8),true,(30121/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(30121/250000)⟩, ⟨areaIndex (2,5,7),false,(24801/40000)⟩, ⟨areaIndex (1,2,5),true,(327519/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(327519/1000000)⟩, ⟨areaIndex (2,4,8),true,(33771/250000)⟩, ⟨areaIndex (1,5,8),true,(1689/15625)⟩,
   ⟨areaIndex (3,5,7),true,(175223/1000000)⟩, ⟨areaIndex (1,2,7),true,(141519/1000000)⟩, ⟨areaIndex (2,5,7),true,(152507/500000)⟩,
   ⟨areaIndex (1,2,3),true,(323971/1000000)⟩, ⟨areaIndex (0,1,4),true,(153043/500000)⟩, ⟨areaIndex (2,3,5),true,(350761/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[50, 58, 5, 70, 71, 61, 6],⟨areaIndex (3,7,8),true,(101673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[42, 7, 9, 67, 4, 3],⟨areaIndex (1,2,7),true,(143723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[42, 60, 65, 6, 84, 12, 82],⟨areaIndex (0,1,8),true,(24097/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 60, 3, 66, 71, 65, 64],⟨areaIndex (3,4,8),true,(60449/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 61, 4, 67, 15, 10],⟨areaIndex (3,5,8),true,(65753/500000)⟩⟩, .regular ⟨.polynomial 8,[4, 62],⟨areaIndex (2,3,5),true,(701523/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[3, 83, 76],⟨areaIndex (0,1,4),true,(61297/200000)⟩⟩, .regular ⟨.polynomial 10,[5, 78, 73],⟨areaIndex (1,2,3),true,(329723/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[71, 8, 65],⟨areaIndex (2,5,7),true,(76621/250000)⟩⟩, .regular ⟨.polynomial 15,[8, 68, 65],⟨areaIndex (3,8,9),true,(287673/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[2, 1, 12, 76, 51],⟨areaIndex (1,2,7),true,(72499/500000)⟩⟩, .regular ⟨.polynomial 13,[13, 6, 83, 74, 52],⟨areaIndex (1,5,8),true,(109629/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(109629/1000000)⟩, ⟨areaIndex (1,2,7),true,(72499/500000)⟩, ⟨areaIndex (3,8,9),true,(287673/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(76621/250000)⟩, ⟨areaIndex (1,2,3),true,(329723/1000000)⟩, ⟨areaIndex (0,1,4),true,(61297/200000)⟩,
   ⟨areaIndex (2,3,5),true,(701523/1000000)⟩, ⟨areaIndex (3,5,8),true,(65753/500000)⟩, ⟨areaIndex (3,4,8),true,(60449/500000)⟩,
   ⟨areaIndex (0,1,8),true,(24097/200000)⟩, ⟨areaIndex (1,2,7),true,(143723/1000000)⟩, ⟨areaIndex (3,7,8),true,(101673/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 3,[4, 70, 6, 82, 14, 8, 63],⟨areaIndex (2,4,8),true,(136847/1000000)⟩⟩, .regular ⟨.polynomial 14,[2, 84, 79],⟨areaIndex (1,2,3),true,(165499/500000)⟩⟩,
   .regular ⟨.polynomial 5,[0],⟨areaIndex (1,2,5),true,(165499/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[67, 81, 86, 4, 0, 56],⟨areaIndex (2,5,7),false,(309779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[66, 74, 4, 86, 5, 81, 7],⟨areaIndex (2,7,8),true,(60503/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[58, 23, 8, 83, 3, 2],⟨areaIndex (1,2,7),true,(72893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[58, 76, 81, 5, 100, 11, 98],⟨areaIndex (0,1,8),true,(15067/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 76, 2, 82, 87, 81, 80],⟨areaIndex (3,4,8),true,(120919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 77, 3, 83, 14, 26],⟨areaIndex (3,5,8),true,(26321/200000)⟩⟩, .regular ⟨.polynomial 9,[2, 98, 91],⟨areaIndex (0,1,4),true,(38317/125000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 93, 88],⟨areaIndex (1,2,3),true,(165893/500000)⟩⟩, .regular ⟨.polynomial 11,[86, 6, 80],⟨areaIndex (2,5,7),true,(153503/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(153503/500000)⟩, ⟨areaIndex (1,2,3),true,(165893/500000)⟩, ⟨areaIndex (0,1,4),true,(38317/125000)⟩,
   ⟨areaIndex (3,5,8),true,(26321/200000)⟩, ⟨areaIndex (3,4,8),true,(120919/1000000)⟩, ⟨areaIndex (0,1,8),true,(15067/125000)⟩,
   ⟨areaIndex (1,2,7),true,(72893/500000)⟩, ⟨areaIndex (2,7,8),true,(60503/500000)⟩, ⟨areaIndex (2,5,7),false,(309779/500000)⟩,
   ⟨areaIndex (1,2,5),true,(165499/500000)⟩, ⟨areaIndex (1,2,3),true,(165499/500000)⟩, ⟨areaIndex (2,4,8),true,(136847/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 12,[1, 0, 9, 90, 65],⟨areaIndex (1,2,7),true,(146243/1000000)⟩⟩, .regular ⟨.polynomial 13,[10, 4, 97, 88, 66],⟨areaIndex (1,5,8),true,(11017/100000)⟩⟩,
   .regular ⟨.polynomial 3,[3, 84, 20, 96, 11, 6, 77],⟨areaIndex (2,4,8),true,(2148/15625)⟩⟩, .regular ⟨.polynomial 14,[2, 98, 93],⟨areaIndex (1,2,3),true,(332243/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[0],⟨areaIndex (1,2,5),true,(332243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[81, 95, 100, 4, 0, 70],⟨areaIndex (2,5,7),false,(9678/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[80, 88, 4, 100, 5, 95, 6],⟨areaIndex (2,7,8),true,(15149/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[72, 37, 7, 97, 3, 2],⟨areaIndex (1,2,7),true,(73263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[72, 90, 95, 5, 114, 10, 112],⟨areaIndex (0,1,8),true,(120543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 90, 2, 96, 101, 95, 94],⟨areaIndex (3,4,8),true,(120927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 91, 3, 97, 28, 40],⟨areaIndex (3,5,8),true,(3291/25000)⟩⟩, .regular ⟨.polynomial 9,[2, 112, 105],⟨areaIndex (0,1,4),true,(306543/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(306543/1000000)⟩, ⟨areaIndex (3,5,8),true,(3291/25000)⟩, ⟨areaIndex (3,4,8),true,(120927/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(120543/1000000)⟩, ⟨areaIndex (1,2,7),true,(73263/500000)⟩, ⟨areaIndex (2,7,8),true,(15149/125000)⟩,
   ⟨areaIndex (2,5,7),false,(9678/15625)⟩, ⟨areaIndex (1,2,5),true,(332243/1000000)⟩, ⟨areaIndex (1,2,3),true,(332243/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(2148/15625)⟩, ⟨areaIndex (1,5,8),true,(11017/100000)⟩, ⟨areaIndex (1,2,7),true,(146243/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 10,[4, 107, 102],⟨areaIndex (1,2,3),true,(166263/500000)⟩⟩, .regular ⟨.polynomial 11,[100, 6, 94],⟨areaIndex (2,5,7),true,(38399/125000)⟩⟩,
   .regular ⟨.polynomial 12,[1, 0, 9, 104, 79],⟨areaIndex (1,2,7),true,(14669/100000)⟩⟩, .regular ⟨.polynomial 13,[10, 4, 111, 102, 80],⟨areaIndex (1,5,8),true,(110363/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[3, 98, 34, 110, 11, 6, 91],⟨areaIndex (2,4,8),true,(137697/1000000)⟩⟩, .regular ⟨.polynomial 14,[2, 112, 107],⟨areaIndex (1,2,3),true,(33269/100000)⟩⟩,
   .regular ⟨.polynomial 5,[0],⟨areaIndex (1,2,5),true,(33269/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[95, 109, 114, 4, 0, 84],⟨areaIndex (2,5,7),false,(154833/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[94, 102, 4, 114, 5, 109, 6],⟨areaIndex (2,7,8),true,(121259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[86, 51, 7, 111, 3, 2],⟨areaIndex (1,2,7),true,(146791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[86, 104, 109, 5, 128, 10, 126],⟨areaIndex (0,1,8),true,(3767/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 104, 2, 110, 41, 53],⟨areaIndex (3,5,8),true,(131653/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(131653/1000000)⟩, ⟨areaIndex (0,1,8),true,(3767/31250)⟩, ⟨areaIndex (1,2,7),true,(146791/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(121259/1000000)⟩, ⟨areaIndex (2,5,7),false,(154833/250000)⟩, ⟨areaIndex (1,2,5),true,(33269/100000)⟩,
   ⟨areaIndex (1,2,3),true,(33269/100000)⟩, ⟨areaIndex (2,4,8),true,(137697/1000000)⟩, ⟨areaIndex (1,5,8),true,(110363/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(14669/100000)⟩, ⟨areaIndex (2,5,7),true,(38399/125000)⟩, ⟨areaIndex (1,2,3),true,(166263/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 9,[1, 125, 118],⟨areaIndex (0,1,4),true,(19159/62500)⟩⟩, .regular ⟨.polynomial 10,[3, 120, 115],⟨areaIndex (1,2,3),true,(332791/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[113, 5, 107],⟨areaIndex (2,5,7),true,(307259/1000000)⟩⟩, .regular ⟨.polynomial 12,[1, 0, 8, 117, 92],⟨areaIndex (1,2,7),true,(2937/20000)⟩⟩,
   .regular ⟨.polynomial 13,[9, 4, 124, 115, 93],⟨areaIndex (1,5,8),true,(110433/1000000)⟩⟩, .regular ⟨.polynomial 14,[1, 124, 119],⟨areaIndex (1,2,3),true,(6657/20000)⟩⟩,
   .regular ⟨.polynomial 16,[5],⟨areaIndex (1,3,4),false,(43341/62500)⟩⟩, .regular ⟨.polynomial 5,[1],⟨areaIndex (1,2,5),true,(6657/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[108, 122, 127, 4, 0, 97],⟨areaIndex (2,5,7),false,(61931/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[107, 115, 4, 127, 5, 122, 6],⟨areaIndex (2,7,8),true,(121283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[99, 64, 7, 124, 4, 2],⟨areaIndex (1,2,7),true,(73443/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 116, 1, 122, 53, 65],⟨areaIndex (3,5,8),true,(65829/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(65829/500000)⟩, ⟨areaIndex (1,2,7),true,(73443/500000)⟩, ⟨areaIndex (2,7,8),true,(121283/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(61931/100000)⟩, ⟨areaIndex (1,2,5),true,(6657/20000)⟩, ⟨areaIndex (1,3,4),false,(43341/62500)⟩,
   ⟨areaIndex (1,2,3),true,(6657/20000)⟩, ⟨areaIndex (1,5,8),true,(110433/1000000)⟩, ⟨areaIndex (1,2,7),true,(2937/20000)⟩,
   ⟨areaIndex (2,5,7),true,(307259/1000000)⟩, ⟨areaIndex (1,2,3),true,(332791/1000000)⟩, ⟨areaIndex (0,1,4),true,(19159/62500)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 10,[1, 131, 126],⟨areaIndex (1,2,3),true,(166443/500000)⟩⟩, .regular ⟨.polynomial 11,[124, 3, 118],⟨areaIndex (2,5,7),true,(307283/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[1, 0, 6, 128, 103],⟨areaIndex (1,2,7),true,(146907/1000000)⟩⟩, .regular ⟨.polynomial 13,[7, 3, 135, 126, 104],⟨areaIndex (1,5,8),true,(55229/500000)⟩⟩,
   .regular ⟨.polynomial 14,[1, 135, 130],⟨areaIndex (1,2,3),true,(332907/1000000)⟩⟩, .regular ⟨.polynomial 5,[0],⟨areaIndex (1,2,5),true,(332907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[118, 132, 137, 3, 0, 107],⟨areaIndex (2,5,7),false,(619303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[117, 125, 3, 137, 4, 132, 5],⟨areaIndex (2,7,8),true,(30323/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[109, 74, 6, 134, 3, 2],⟨areaIndex (1,2,7),true,(3673/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 126, 1, 132, 63, 75],⟨areaIndex (3,5,8),true,(131659/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 141, 136],⟨areaIndex (1,2,3),true,(8323/25000)⟩⟩, .regular ⟨.polynomial 11,[134, 3, 128],⟨areaIndex (2,5,7),true,(76823/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(76823/250000)⟩, ⟨areaIndex (1,2,3),true,(8323/25000)⟩, ⟨areaIndex (3,5,8),true,(131659/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(3673/25000)⟩, ⟨areaIndex (2,7,8),true,(30323/250000)⟩, ⟨areaIndex (2,5,7),false,(619303/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(332907/1000000)⟩, ⟨areaIndex (1,2,3),true,(332907/1000000)⟩, ⟨areaIndex (1,5,8),true,(55229/500000)⟩,
   ⟨areaIndex (1,2,7),true,(146907/1000000)⟩, ⟨areaIndex (2,5,7),true,(307283/1000000)⟩, ⟨areaIndex (1,2,3),true,(166443/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 12,[1, 0, 6, 138, 113],⟨areaIndex (1,2,7),true,(9183/62500)⟩⟩, .regular ⟨.polynomial 13,[7, 3, 145, 136, 114],⟨areaIndex (1,5,8),true,(110467/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 150, 68, 27, 8, 152, 125],⟨areaIndex (0,2,8),true,(7397/50000)⟩⟩, .regular ⟨.polynomial 14,[2, 146, 141],⟨areaIndex (1,2,3),true,(5202/15625)⟩⟩,
   .regular ⟨.polynomial 5,[0],⟨areaIndex (1,2,5),true,(5202/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[129, 143, 148, 4, 30, 2, 155],⟨areaIndex (0,7,8),true,(104053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[128, 136, 4, 148, 5, 143, 6],⟨areaIndex (2,7,8),true,(24259/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[120, 85, 7, 145, 3, 2],⟨areaIndex (1,2,7),true,(146933/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[156, 2, 137],⟨areaIndex (0,5,7),true,(290053/1000000)⟩⟩, .regular ⟨.polynomial 10,[1, 152, 147],⟨areaIndex (1,2,3),true,(332933/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[145, 3, 139],⟨areaIndex (2,5,7),true,(61459/200000)⟩⟩, .regular ⟨.polynomial 12,[1, 0, 6, 149, 124],⟨areaIndex (1,2,7),true,(29387/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(29387/200000)⟩, ⟨areaIndex (2,5,7),true,(61459/200000)⟩, ⟨areaIndex (1,2,3),true,(332933/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(290053/1000000)⟩, ⟨areaIndex (1,2,7),true,(146933/1000000)⟩, ⟨areaIndex (2,7,8),true,(24259/200000)⟩,
   ⟨areaIndex (0,7,8),true,(104053/1000000)⟩, ⟨areaIndex (1,2,5),true,(5202/15625)⟩, ⟨areaIndex (1,2,3),true,(5202/15625)⟩,
   ⟨areaIndex (0,2,8),true,(7397/50000)⟩, ⟨areaIndex (1,5,8),true,(110467/1000000)⟩, ⟨areaIndex (1,2,7),true,(9183/62500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 14,[0, 155, 150],⟨areaIndex (1,2,3),true,(66587/200000)⟩⟩, .regular ⟨.polynomial 5,[0],⟨areaIndex (1,2,5),true,(66587/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[127, 92, 3, 152, 1, 0],⟨areaIndex (1,2,7),true,(146937/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(146937/1000000)⟩, ⟨areaIndex (1,2,5),true,(66587/200000)⟩, ⟨areaIndex (1,2,3),true,(66587/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(290053/1000000)⟩, ⟨areaIndex (1,2,3),true,(66587/200000)⟩, ⟨areaIndex (1,2,7),true,(146937/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(43341/62500)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(61459/200000)⟩, ⟨areaIndex (3,8,9),true,(287673/1000000)⟩]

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
  have hsub : exported.all (state11.contains) = true := by decide +kernel
  intro e he
  exact hb12 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmppStage0
