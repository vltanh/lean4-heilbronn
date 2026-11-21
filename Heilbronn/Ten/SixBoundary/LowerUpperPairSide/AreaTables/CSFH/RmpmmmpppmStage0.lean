module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpppmStage0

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
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(480781457/500000000)⟩, ⟨areaIndex (2,3,4),false,(865697549/1000000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩]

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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .affine (2,4,5,8)

def clause3 : Clause := [(relation3.index facts true).getD []]

def terms4 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause4 : Clause := [(terms4.index facts).getD []]

theorem clause4_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause4).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms4 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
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

def relation8 : Relation := .fan (0,3,5) 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .fan (1,2,4) 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .fan (2,3,4) 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .fan (2,3,8) 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .fan (2,4,5) 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def terms14 : SignedPoly := [((1),[(2,3,8),(1,2,3)]), ((-1023/1000),[(2,3,8)]), ((1023/1000),[(1,3,8)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 8) (c := 0) (d := 1) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation15 : Relation := .fan (3,5,7) 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 7 8 1 2 3 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (1,4,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   clause4_holds S hbox hs,
   clause5_holds S hs,
   clause6_holds S hs,
   clause7_holds S hs,
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   clause14_holds S hs,
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 23, 16],⟨areaIndex (3,5,7),false,(775563/1000000)⟩⟩, .regular ⟨.polynomial 1,[25, 20, 24, 21, 2],⟨areaIndex (2,5,7),true,(104527/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[26, 7, 0, 12, 1],⟨areaIndex (2,5,8),true,(95753/1000000)⟩⟩, .regular ⟨.polynomial 3,[21, 0, 10],⟨areaIndex (2,4,5),true,(281753/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[21],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 5,[36],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 6,[19],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 6,[31],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 7,[4],⟨areaIndex (2,3,4),false,(718247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[13, 23, 41, 46, 45, 34, 20],⟨areaIndex (3,4,7),true,(2857/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[14, 24, 42, 47, 44, 32, 18],⟨areaIndex (3,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[13, 23, 37, 38, 49, 46, 44],⟨areaIndex (0,5,8),true,(56171/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(56171/500000)⟩, ⟨areaIndex (3,7,8),true,(4717/40000)⟩, ⟨areaIndex (3,4,7),true,(2857/20000)⟩,
   ⟨areaIndex (2,3,4),false,(718247/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,4,5),true,(281753/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(95753/1000000)⟩, ⟨areaIndex (2,5,7),true,(104527/1000000)⟩, ⟨areaIndex (3,5,7),false,(775563/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[3, 2, 31, 35, 36, 8],⟨areaIndex (2,5,7),true,(63171/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[4, 3, 32, 36, 6, 26],⟨areaIndex (3,5,7),false,(330039/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[5, 4, 33, 37, 9, 6],⟨areaIndex (4,5,7),false,(573909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 20, 4, 25, 39, 2],⟨areaIndex (2,5,8),true,(115579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 21, 22, 23, 46, 10, 45],⟨areaIndex (1,2,8),true,(153281/1000000)⟩⟩, .regular ⟨.polynomial 8,[51, 5, 27],⟨areaIndex (0,3,5),true,(149171/500000)⟩⟩,
   .regular ⟨.polynomial 9,[1, 44, 36],⟨areaIndex (1,2,4),true,(339281/1000000)⟩⟩, .regular ⟨.polynomial 10,[42, 38, 9],⟨areaIndex (2,3,4),true,(6577/20000)⟩⟩,
   .regular ⟨.polynomial 11,[43, 35, 9],⟨areaIndex (2,3,8),true,(12157/40000)⟩⟩, .regular ⟨.polynomial 12,[39, 5, 28],⟨areaIndex (2,4,5),true,(301579/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[46, 41, 45, 0, 13],⟨areaIndex (2,5,7),true,(128909/1000000)⟩⟩, .regular ⟨.polynomial 13,[47, 34, 44, 36, 14],⟨areaIndex (3,5,9),true,(50951/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(50951/500000)⟩, ⟨areaIndex (2,5,7),true,(128909/1000000)⟩, ⟨areaIndex (2,4,5),true,(301579/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(12157/40000)⟩, ⟨areaIndex (2,3,4),true,(6577/20000)⟩, ⟨areaIndex (1,2,4),true,(339281/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(149171/500000)⟩, ⟨areaIndex (1,2,8),true,(153281/1000000)⟩, ⟨areaIndex (2,5,8),true,(115579/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(573909/1000000)⟩, ⟨areaIndex (3,5,7),false,(330039/500000)⟩, ⟨areaIndex (2,5,7),true,(63171/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 2,[48, 29, 1, 34, 10],⟨areaIndex (2,5,8),true,(115941/1000000)⟩⟩, .regular ⟨.polynomial 3,[43, 0, 32],⟨areaIndex (2,4,5),true,(301941/1000000)⟩⟩,
   .support 14 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [5, 29] ⟨areaIndex (1,3,8),true,(97743/1000000)⟩, .regular ⟨.polynomial 7,[7],⟨areaIndex (2,4,5),false,(13423/20000)⟩⟩,
   .regular ⟨.polynomial 7,[2],⟨areaIndex (2,3,4),false,(698059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[33, 43, 61, 66, 65, 9, 40],⟨areaIndex (3,4,7),true,(14953/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[34, 44, 62, 67, 64, 9, 38],⟨areaIndex (3,7,8),true,(24253/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[33, 43, 57, 4, 69, 13, 64],⟨areaIndex (0,5,8),true,(114353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[3, 2, 51, 55, 56, 6],⟨areaIndex (2,5,7),true,(26537/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[4, 3, 52, 56, 26, 46],⟨areaIndex (3,5,7),false,(652937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[5, 4, 53, 57, 6, 26],⟨areaIndex (4,5,7),false,(16659/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 40, 4, 45, 59, 2],⟨areaIndex (2,5,8),true,(117747/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(117747/1000000)⟩, ⟨areaIndex (4,5,7),false,(16659/31250)⟩, ⟨areaIndex (3,5,7),false,(652937/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(26537/200000)⟩, ⟨areaIndex (0,5,8),true,(114353/1000000)⟩, ⟨areaIndex (3,7,8),true,(24253/200000)⟩,
   ⟨areaIndex (3,4,7),true,(14953/100000)⟩, ⟨areaIndex (2,3,4),false,(698059/1000000)⟩, ⟨areaIndex (2,4,5),false,(13423/20000)⟩,
   ⟨areaIndex (1,3,8),true,(97743/1000000)⟩, ⟨areaIndex (2,4,5),true,(301941/1000000)⟩, ⟨areaIndex (2,5,8),true,(115941/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 41, 42, 43, 17, 30, 65],⟨areaIndex (1,2,8),true,(168413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 42, 43, 44, 48, 13, 46],⟨areaIndex (3,8,9),true,(94553/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[72, 6, 48],⟨areaIndex (0,3,5),true,(300353/1000000)⟩⟩, .regular ⟨.polynomial 9,[2, 65, 57],⟨areaIndex (1,2,4),true,(354413/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[63, 59, 10],⟨areaIndex (2,3,4),true,(33553/100000)⟩⟩, .regular ⟨.polynomial 11,[64, 56, 10],⟨areaIndex (2,3,8),true,(61453/200000)⟩⟩,
   .regular ⟨.polynomial 12,[60, 6, 49],⟨areaIndex (2,4,5),true,(303747/1000000)⟩⟩, .regular ⟨.polynomial 1,[67, 62, 66, 0, 14],⟨areaIndex (2,5,7),true,(66463/500000)⟩⟩,
   .regular ⟨.polynomial 13,[68, 55, 65, 57, 15],⟨areaIndex (3,5,9),true,(104849/1000000)⟩⟩, .regular ⟨.polynomial 2,[69, 50, 1, 55, 11],⟨areaIndex (2,5,8),true,(117781/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[64, 0, 53],⟨areaIndex (2,4,5),true,(303781/1000000)⟩⟩, .support 14 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [5, 50] ⟨areaIndex (1,3,8),true,(98817/1000000)⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(98817/1000000)⟩, ⟨areaIndex (2,4,5),true,(303781/1000000)⟩, ⟨areaIndex (2,5,8),true,(117781/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(104849/1000000)⟩, ⟨areaIndex (2,5,7),true,(66463/500000)⟩, ⟨areaIndex (2,4,5),true,(303747/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(61453/200000)⟩, ⟨areaIndex (2,3,4),true,(33553/100000)⟩, ⟨areaIndex (1,2,4),true,(354413/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(300353/1000000)⟩, ⟨areaIndex (3,8,9),true,(94553/1000000)⟩, ⟨areaIndex (1,2,8),true,(168413/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 7,[7],⟨areaIndex (2,4,5),false,(66447/100000)⟩⟩, .regular ⟨.polynomial 7,[2],⟨areaIndex (2,3,4),false,(696219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[54, 64, 82, 87, 86, 9, 61],⟨areaIndex (3,4,7),true,(6017/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[55, 65, 83, 88, 85, 9, 13],⟨areaIndex (3,7,8),true,(381/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[54, 64, 78, 4, 90, 13, 85],⟨areaIndex (0,5,8),true,(57281/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[3, 2, 72, 76, 77, 6],⟨areaIndex (2,5,7),true,(66641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[4, 3, 73, 77, 47, 67],⟨areaIndex (3,5,7),false,(326133/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[5, 4, 74, 78, 6, 47],⟨areaIndex (4,5,7),false,(131957/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 61, 4, 66, 80, 2],⟨areaIndex (2,5,8),true,(117953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 62, 63, 64, 17, 51, 86],⟨areaIndex (1,2,8),true,(171831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 63, 64, 65, 69, 13, 67],⟨areaIndex (3,8,9),true,(95087/1000000)⟩⟩, .regular ⟨.polynomial 8,[93, 6, 69],⟨areaIndex (0,3,5),true,(150281/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(150281/500000)⟩, ⟨areaIndex (3,8,9),true,(95087/1000000)⟩, ⟨areaIndex (1,2,8),true,(171831/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(117953/1000000)⟩, ⟨areaIndex (4,5,7),false,(131957/250000)⟩, ⟨areaIndex (3,5,7),false,(326133/500000)⟩,
   ⟨areaIndex (2,5,7),true,(66641/500000)⟩, ⟨areaIndex (0,5,8),true,(57281/500000)⟩, ⟨areaIndex (3,7,8),true,(381/3125)⟩,
   ⟨areaIndex (3,4,7),true,(6017/40000)⟩, ⟨areaIndex (2,3,4),false,(696219/1000000)⟩, ⟨areaIndex (2,4,5),false,(66447/100000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 9,[2, 86, 78],⟨areaIndex (1,2,4),true,(357831/1000000)⟩⟩, .regular ⟨.polynomial 10,[84, 80, 10],⟨areaIndex (2,3,4),true,(13457/40000)⟩⟩,
   .regular ⟨.polynomial 11,[85, 77, 10],⟨areaIndex (2,3,8),true,(3849/12500)⟩⟩, .regular ⟨.polynomial 12,[81, 6, 70],⟨areaIndex (2,4,5),true,(303953/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[88, 83, 87, 0, 14],⟨areaIndex (2,5,7),true,(26661/200000)⟩⟩, .regular ⟨.polynomial 13,[89, 76, 86, 78, 15],⟨areaIndex (3,5,9),true,(52563/500000)⟩⟩,
   .regular ⟨.polynomial 2,[90, 71, 1, 76, 11],⟨areaIndex (2,5,8),true,(117957/1000000)⟩⟩, .regular ⟨.polynomial 3,[85, 0, 74],⟨areaIndex (2,4,5),true,(303957/1000000)⟩⟩,
   .support 14 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [5, 71] ⟨areaIndex (1,3,8),true,(24757/250000)⟩, .regular ⟨.polynomial 7,[7],⟨areaIndex (2,4,5),false,(26543/40000)⟩⟩,
   .regular ⟨.polynomial 7,[2],⟨areaIndex (2,3,4),false,(696043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[75, 85, 103, 108, 107, 9, 82],⟨areaIndex (3,4,7),true,(30109/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(30109/200000)⟩, ⟨areaIndex (2,3,4),false,(696043/1000000)⟩, ⟨areaIndex (2,4,5),false,(26543/40000)⟩,
   ⟨areaIndex (1,3,8),true,(24757/250000)⟩, ⟨areaIndex (2,4,5),true,(303957/1000000)⟩, ⟨areaIndex (2,5,8),true,(117957/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(52563/500000)⟩, ⟨areaIndex (2,5,7),true,(26661/200000)⟩, ⟨areaIndex (2,4,5),true,(303953/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(3849/12500)⟩, ⟨areaIndex (2,3,4),true,(13457/40000)⟩, ⟨areaIndex (1,2,4),true,(357831/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[76, 86, 104, 109, 106, 9, 13],⟨areaIndex (3,7,8),true,(763/6250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[75, 85, 99, 4, 111, 13, 106],⟨areaIndex (0,5,8),true,(14323/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[3, 2, 93, 97, 98, 6],⟨areaIndex (2,5,7),true,(133339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[4, 3, 94, 98, 68, 88],⟨areaIndex (3,5,7),false,(326101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[5, 4, 95, 99, 6, 68],⟨areaIndex (4,5,7),false,(527137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 82, 4, 87, 101, 2],⟨areaIndex (2,5,8),true,(117973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 83, 84, 85, 17, 72, 107],⟨areaIndex (1,2,8),true,(172537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 84, 85, 86, 90, 13, 88],⟨areaIndex (3,8,9),true,(95139/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[114, 6, 90],⟨areaIndex (0,3,5),true,(37573/125000)⟩⟩, .regular ⟨.polynomial 9,[2, 107, 99],⟨areaIndex (1,2,4),true,(358537/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[105, 101, 10],⟨areaIndex (2,3,4),true,(67309/200000)⟩⟩, .regular ⟨.polynomial 11,[106, 98, 10],⟨areaIndex (2,3,8),true,(3851/12500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(3851/12500)⟩, ⟨areaIndex (2,3,4),true,(67309/200000)⟩, ⟨areaIndex (1,2,4),true,(358537/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(37573/125000)⟩, ⟨areaIndex (3,8,9),true,(95139/1000000)⟩, ⟨areaIndex (1,2,8),true,(172537/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(117973/1000000)⟩, ⟨areaIndex (4,5,7),false,(527137/1000000)⟩, ⟨areaIndex (3,5,7),false,(326101/500000)⟩,
   ⟨areaIndex (2,5,7),true,(133339/1000000)⟩, ⟨areaIndex (0,5,8),true,(14323/125000)⟩, ⟨areaIndex (3,7,8),true,(763/6250)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 12,[102, 6, 91],⟨areaIndex (2,4,5),true,(303973/1000000)⟩⟩, .regular ⟨.polynomial 13,[109, 96, 106, 98, 14],⟨areaIndex (3,5,9),true,(1643/15625)⟩⟩,
   .support 14 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [2, 89] ⟨areaIndex (1,3,8),true,(99079/1000000)⟩, .regular ⟨.polynomial 7,[4],⟨areaIndex (2,4,5),false,(132691/200000)⟩⟩,
   .regular ⟨.polynomial 7,[3],⟨areaIndex (2,3,4),false,(696027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[93, 103, 121, 126, 125, 6, 100],⟨areaIndex (3,4,7),true,(150561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[94, 104, 122, 127, 124, 6, 10],⟨areaIndex (3,7,8),true,(30527/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[93, 103, 117, 4, 129, 10, 124],⟨areaIndex (0,5,8),true,(57293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[3, 2, 111, 115, 116, 7],⟨areaIndex (2,5,7),true,(4167/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[4, 3, 112, 116, 86, 106],⟨areaIndex (3,5,7),false,(163049/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[5, 4, 113, 117, 6, 86],⟨areaIndex (4,5,7),false,(263523/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 100, 4, 105, 119, 2],⟨areaIndex (2,5,8),true,(4719/40000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(4719/40000)⟩, ⟨areaIndex (4,5,7),false,(263523/500000)⟩, ⟨areaIndex (3,5,7),false,(163049/250000)⟩,
   ⟨areaIndex (2,5,7),true,(4167/31250)⟩, ⟨areaIndex (0,5,8),true,(57293/500000)⟩, ⟨areaIndex (3,7,8),true,(30527/250000)⟩,
   ⟨areaIndex (3,4,7),true,(150561/1000000)⟩, ⟨areaIndex (2,3,4),false,(696027/1000000)⟩, ⟨areaIndex (2,4,5),false,(132691/200000)⟩,
   ⟨areaIndex (1,3,8),true,(99079/1000000)⟩, ⟨areaIndex (3,5,9),true,(1643/15625)⟩, ⟨areaIndex (2,4,5),true,(303973/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 101, 102, 103, 14, 90, 125],⟨areaIndex (1,2,8),true,(43169/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 102, 103, 104, 108, 11, 106],⟨areaIndex (3,8,9),true,(11893/125000)⟩⟩,
   .regular ⟨.polynomial 8,[132, 6, 108],⟨areaIndex (0,3,5),true,(150293/500000)⟩⟩, .regular ⟨.polynomial 9,[2, 125, 117],⟨areaIndex (1,2,4),true,(89669/250000)⟩⟩,
   .regular ⟨.polynomial 10,[123, 119, 10],⟨areaIndex (2,3,4),true,(336561/1000000)⟩⟩, .regular ⟨.polynomial 11,[124, 116, 10],⟨areaIndex (2,3,8),true,(77027/250000)⟩⟩,
   .regular ⟨.polynomial 12,[120, 6, 109],⟨areaIndex (2,4,5),true,(12159/40000)⟩⟩, .support 14 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [1, 106] ⟨areaIndex (1,3,8),true,(6193/62500)⟩,
   .regular ⟨.polynomial 7,[3],⟨areaIndex (2,4,5),false,(663439/1000000)⟩⟩, .regular ⟨.polynomial 7,[2],⟨areaIndex (2,3,4),false,(27841/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[110, 120, 138, 143, 142, 5, 117],⟨areaIndex (3,4,7),true,(150563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[111, 121, 139, 144, 141, 5, 9],⟨areaIndex (3,7,8),true,(122113/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(122113/1000000)⟩, ⟨areaIndex (3,4,7),true,(150563/1000000)⟩, ⟨areaIndex (2,3,4),false,(27841/40000)⟩,
   ⟨areaIndex (2,4,5),false,(663439/1000000)⟩, ⟨areaIndex (1,3,8),true,(6193/62500)⟩, ⟨areaIndex (2,4,5),true,(12159/40000)⟩,
   ⟨areaIndex (2,3,8),true,(77027/250000)⟩, ⟨areaIndex (2,3,4),true,(336561/1000000)⟩, ⟨areaIndex (1,2,4),true,(89669/250000)⟩,
   ⟨areaIndex (0,3,5),true,(150293/500000)⟩, ⟨areaIndex (3,8,9),true,(11893/125000)⟩, ⟨areaIndex (1,2,8),true,(43169/250000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[110, 120, 134, 4, 146, 9, 141],⟨areaIndex (0,5,8),true,(114587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[3, 2, 128, 132, 4, 101],⟨areaIndex (4,5,7),false,(263517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[0, 115, 116, 117, 10, 104, 139],⟨areaIndex (1,2,8),true,(86351/500000)⟩⟩, .regular ⟨.polynomial 8,[145, 2, 121],⟨areaIndex (0,3,5),true,(300587/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[1, 138, 130],⟨areaIndex (1,2,4),true,(179351/500000)⟩⟩, .regular ⟨.polynomial 10,[136, 132, 6],⟨areaIndex (2,3,4),true,(336563/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[137, 129, 6],⟨areaIndex (2,3,8),true,(308113/1000000)⟩⟩, .regular ⟨.polynomial 15,[125, 7, 120],⟨areaIndex (3,5,7),true,(308113/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[147, 121, 144, 131, 110, 8, 109],⟨areaIndex (1,7,8),true,(128313/1000000)⟩⟩, .regular ⟨.polynomial 17,[143, 0, 123],⟨areaIndex (1,4,7),true,(314313/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[4],⟨areaIndex (2,4,5),false,(663437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 12, 138, 142, 0, 111],⟨areaIndex (4,5,7),false,(527033/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(527033/1000000)⟩, ⟨areaIndex (2,4,5),false,(663437/1000000)⟩, ⟨areaIndex (1,4,7),true,(314313/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(128313/1000000)⟩, ⟨areaIndex (3,5,7),true,(308113/1000000)⟩, ⟨areaIndex (2,3,8),true,(308113/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(336563/1000000)⟩, ⟨areaIndex (1,2,4),true,(179351/500000)⟩, ⟨areaIndex (0,3,5),true,(300587/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(86351/500000)⟩, ⟨areaIndex (4,5,7),false,(263517/500000)⟩, ⟨areaIndex (0,5,8),true,(114587/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[0, 125, 126, 127, 7, 114, 149],⟨areaIndex (1,2,8),true,(172707/1000000)⟩⟩, .regular ⟨.polynomial 9,[0, 147, 139],⟨areaIndex (1,2,4),true,(358707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 127, 128, 129, 0, 116, 151],⟨areaIndex (1,2,8),true,(43177/250000)⟩⟩, .regular ⟨.polynomial 9,[0, 149, 141],⟨areaIndex (1,2,4),true,(89677/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(89677/250000)⟩, ⟨areaIndex (1,2,8),true,(43177/250000)⟩, ⟨areaIndex (1,2,4),true,(358707/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(172707/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(300587/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(114587/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(89677/250000)⟩, ⟨areaIndex (1,4,7),true,(314313/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(336563/1000000)⟩, ⟨areaIndex (2,3,8),true,(308113/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(308113/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state10.contains) = true := by decide +kernel
  intro e he
  exact hb11 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpppmStage0
