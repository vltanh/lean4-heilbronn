module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmpmmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((474523/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(88121/100000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((19849/50000),(881851/1000000)), ((191429/1000000),(683183/1000000)), ((21133/200000),(645551/1000000)), ((147491/500000),(907/1000)), ((71/100),(1)), ((119863/1000000),(131283/250000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,3,5),false,(955869361/1000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,5,9),true,(58661634611/250000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (955869361/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (58661634611/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,5,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,9) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,2,5,7,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨9,3,5,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 7 8 2 3 5 9

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 8 9 2 3 5 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .affine (3,5,7,9)

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .affine (3,7,8,9)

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

def terms11 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation13 : Relation := .fan (1,2,3) 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .fan (3,8,9) 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 3 5 7 8 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,3,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 7 9 1 2 3 5

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,3,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   clause10_holds S hs,
   clause11_holds S hs,
   clause12_holds S hs,
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 11, 6],⟨areaIndex (3,5,7),false,(628107/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 15, 6],⟨areaIndex (3,8,9),false,(628107/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[24, 15, 23, 17, 3],⟨areaIndex (3,7,9),true,(47333/500000)⟩⟩, .regular ⟨.polynomial 3,[17, 9, 16, 10, 2],⟨areaIndex (5,8,9),true,(58263/500000)⟩⟩,
   .regular ⟨.polynomial 4,[31, 17, 28, 25, 6],⟨areaIndex (2,5,9),true,(61343/500000)⟩⟩, .regular ⟨.polynomial 5,[18, 9, 2, 1, 3],⟨areaIndex (5,7,9),true,(60159/500000)⟩⟩,
   .regular ⟨.polynomial 6,[29, 10, 1, 18, 27, 13, 6],⟨areaIndex (2,7,8),true,(51959/500000)⟩⟩, .regular ⟨.polynomial 7,[30, 11, 22, 24, 29, 3, 5],⟨areaIndex (2,5,7),true,(161319/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[8, 5, 2],⟨areaIndex (3,5,7),false,(599123/1000000)⟩⟩, .regular ⟨.polynomial 9,[21, 6, 13],⟨areaIndex (3,8,9),true,(140333/500000)⟩⟩,
   .regular ⟨.polynomial 10,[38],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 11,[27],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(140333/500000)⟩,
   ⟨areaIndex (3,5,7),false,(599123/1000000)⟩, ⟨areaIndex (2,5,7),true,(161319/1000000)⟩, ⟨areaIndex (2,7,8),true,(51959/500000)⟩,
   ⟨areaIndex (5,7,9),true,(60159/500000)⟩, ⟨areaIndex (2,5,9),true,(61343/500000)⟩, ⟨areaIndex (5,8,9),true,(58263/500000)⟩,
   ⟨areaIndex (3,7,9),true,(47333/500000)⟩, ⟨areaIndex (3,8,9),false,(628107/1000000)⟩, ⟨areaIndex (3,5,7),false,(628107/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[0, 27, 4, 34, 0],⟨areaIndex (2,5,7),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[1, 28, 5, 35, 34, 26],⟨areaIndex (3,7,9),true,(99767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 21, 26, 28, 37, 6],⟨areaIndex (2,5,8),true,(4149/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[6, 22, 27, 29, 28, 9],⟨areaIndex (5,8,9),true,(31601/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[16, 10, 2, 31, 44, 5, 43],⟨areaIndex (1,2,7),true,(143283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[17, 1, 7, 31, 5, 38],⟨areaIndex (2,3,8),false,(325969/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[18, 2, 8, 32, 18],⟨areaIndex (3,8,9),false,(594703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 23, 5, 31, 42, 4, 14],⟨areaIndex (2,5,7),true,(213719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[1, 24, 6, 32, 33, 4],⟨areaIndex (5,7,9),true,(129733/1000000)⟩⟩, .regular ⟨.polynomial 12,[14, 28],⟨areaIndex (2,3,5),true,(87971/125000)⟩⟩,
   .regular ⟨.polynomial 13,[5, 47, 44],⟨areaIndex (1,2,3),true,(329283/1000000)⟩⟩, .regular ⟨.polynomial 0,[23, 9, 2],⟨areaIndex (3,5,7),false,(584607/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(584607/1000000)⟩, ⟨areaIndex (1,2,3),true,(329283/1000000)⟩, ⟨areaIndex (2,3,5),true,(87971/125000)⟩,
   ⟨areaIndex (5,7,9),true,(129733/1000000)⟩, ⟨areaIndex (2,5,7),true,(213719/1000000)⟩, ⟨areaIndex (3,8,9),false,(594703/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(325969/500000)⟩, ⟨areaIndex (1,2,7),true,(143283/1000000)⟩, ⟨areaIndex (5,8,9),true,(31601/250000)⟩,
   ⟨areaIndex (2,5,8),true,(4149/31250)⟩, ⟨areaIndex (3,7,9),true,(99767/1000000)⟩, ⟨areaIndex (2,5,7),false,(107/200)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 14,[36, 10, 28],⟨areaIndex (3,8,9),true,(285767/1000000)⟩⟩, .regular ⟨.polynomial 15,[14, 46, 52, 3, 28],⟨areaIndex (2,5,9),true,(8231/62500)⟩⟩,
   .regular ⟨.polynomial 3,[40, 5, 39, 33, 2],⟨areaIndex (5,8,9),true,(819/6250)⟩⟩, .regular ⟨.polynomial 16,[49, 37, 47, 42, 14],⟨areaIndex (3,4,7),true,(48499/500000)⟩⟩,
   .regular ⟨.polynomial 17,[35, 49, 32, 6, 1, 50, 10],⟨areaIndex (5,7,9),true,(132353/1000000)⟩⟩, .regular ⟨.polynomial 6,[7, 33, 3, 41, 50, 36, 29],⟨areaIndex (2,7,8),true,(106063/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[52, 50, 2],⟨areaIndex (2,3,4),true,(141499/500000)⟩⟩, .regular ⟨.polynomial 8,[31, 17, 2],⟨areaIndex (3,5,7),false,(581987/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[9],⟨areaIndex (1,2,5),true,(329283/1000000)⟩⟩, .regular ⟨.polynomial 19,[2],⟨areaIndex (2,4,5),false,(358501/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 41, 46, 48, 12, 14],⟨areaIndex (2,5,8),true,(36653/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[3, 42, 47, 49, 48, 6],⟨areaIndex (5,8,9),true,(132049/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(132049/1000000)⟩, ⟨areaIndex (2,5,8),true,(36653/250000)⟩, ⟨areaIndex (2,4,5),false,(358501/500000)⟩,
   ⟨areaIndex (1,2,5),true,(329283/1000000)⟩, ⟨areaIndex (3,5,7),false,(581987/1000000)⟩, ⟨areaIndex (2,3,4),true,(141499/500000)⟩,
   ⟨areaIndex (2,7,8),true,(106063/1000000)⟩, ⟨areaIndex (5,7,9),true,(132353/1000000)⟩, ⟨areaIndex (3,4,7),true,(48499/500000)⟩,
   ⟨areaIndex (5,8,9),true,(819/6250)⟩, ⟨areaIndex (2,5,9),true,(8231/62500)⟩, ⟨areaIndex (3,8,9),true,(285767/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[36, 7, 22, 51, 13, 3, 63],⟨areaIndex (1,2,7),true,(160369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[37, 1, 12, 51, 25, 58],⟨areaIndex (2,3,8),false,(645649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[38, 2, 13, 52, 38],⟨areaIndex (3,8,9),false,(294529/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 43, 25, 51, 17, 4, 13],⟨areaIndex (2,5,7),true,(11227/50000)⟩⟩,
   .regular ⟨.polynomial 12,[10, 47],⟨areaIndex (2,3,5),true,(705913/1000000)⟩⟩, .regular ⟨.polynomial 13,[4, 66, 63],⟨areaIndex (1,2,3),true,(346369/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 63, 69, 1, 45],⟨areaIndex (2,5,9),true,(69361/500000)⟩⟩, .regular ⟨.polynomial 17,[50, 64, 47, 2, 7, 65, 5],⟨areaIndex (5,7,9),true,(8381/62500)⟩⟩,
   .regular ⟨.polynomial 6,[3, 48, 1, 56, 65, 51, 44],⟨areaIndex (2,7,8),true,(107111/1000000)⟩⟩, .regular ⟨.polynomial 8,[45, 31, 1],⟨areaIndex (3,5,7),false,(145061/250000)⟩⟩,
   .regular ⟨.polynomial 10,[4],⟨areaIndex (1,2,5),true,(346369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 54, 59, 61, 6, 7],⟨areaIndex (2,5,8),true,(14913/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(14913/100000)⟩, ⟨areaIndex (1,2,5),true,(346369/1000000)⟩, ⟨areaIndex (3,5,7),false,(145061/250000)⟩,
   ⟨areaIndex (2,7,8),true,(107111/1000000)⟩, ⟨areaIndex (5,7,9),true,(8381/62500)⟩, ⟨areaIndex (2,5,9),true,(69361/500000)⟩,
   ⟨areaIndex (1,2,3),true,(346369/1000000)⟩, ⟨areaIndex (2,3,5),true,(705913/1000000)⟩, ⟨areaIndex (2,5,7),true,(11227/50000)⟩,
   ⟨areaIndex (3,8,9),false,(294529/500000)⟩, ⟨areaIndex (2,3,8),false,(645649/1000000)⟩, ⟨areaIndex (1,2,7),true,(160369/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[2, 55, 60, 62, 61, 4],⟨areaIndex (5,8,9),true,(5309/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[49, 5, 35, 64, 7, 2, 76],⟨areaIndex (1,2,7),true,(165783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[50, 1, 25, 64, 38, 71],⟨areaIndex (2,3,8),false,(128979/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[51, 2, 26, 65, 51],⟨areaIndex (3,8,9),false,(294191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 56, 38, 64, 11, 4, 9],⟨areaIndex (2,5,7),true,(230137/1000000)⟩⟩, .regular ⟨.polynomial 12,[8, 60],⟨areaIndex (2,3,5),true,(706961/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[4, 79, 76],⟨areaIndex (1,2,3),true,(351783/1000000)⟩⟩, .regular ⟨.polynomial 15,[8, 76, 82, 1, 58],⟨areaIndex (2,5,9),true,(4411/31250)⟩⟩,
   .regular ⟨.polynomial 17,[63, 77, 60, 2, 7, 78, 5],⟨areaIndex (5,7,9),true,(67251/500000)⟩⟩, .regular ⟨.polynomial 6,[3, 61, 1, 69, 78, 64, 57],⟨areaIndex (2,7,8),true,(26877/250000)⟩⟩,
   .regular ⟨.polynomial 8,[58, 44, 1],⟨areaIndex (3,5,7),false,(289919/500000)⟩⟩, .regular ⟨.polynomial 10,[4],⟨areaIndex (1,2,5),true,(351783/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(351783/1000000)⟩, ⟨areaIndex (3,5,7),false,(289919/500000)⟩, ⟨areaIndex (2,7,8),true,(26877/250000)⟩,
   ⟨areaIndex (5,7,9),true,(67251/500000)⟩, ⟨areaIndex (2,5,9),true,(4411/31250)⟩, ⟨areaIndex (1,2,3),true,(351783/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(706961/1000000)⟩, ⟨areaIndex (2,5,7),true,(230137/1000000)⟩, ⟨areaIndex (3,8,9),false,(294191/500000)⟩,
   ⟨areaIndex (2,3,8),false,(128979/200000)⟩, ⟨areaIndex (1,2,7),true,(165783/1000000)⟩, ⟨areaIndex (5,8,9),true,(5309/40000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 67, 72, 74, 6, 7],⟨areaIndex (2,5,8),true,(1503/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[2, 68, 73, 75, 74, 4],⟨areaIndex (5,8,9),true,(132883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[62, 5, 48, 77, 7, 2, 89],⟨areaIndex (1,2,7),true,(167467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[63, 1, 38, 77, 51, 84],⟨areaIndex (2,3,8),false,(644719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[64, 2, 39, 78, 64],⟨areaIndex (3,8,9),false,(9191/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 69, 51, 77, 11, 4, 9],⟨areaIndex (2,5,7),true,(232159/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 73],⟨areaIndex (2,3,5),true,(353679/500000)⟩⟩, .regular ⟨.polynomial 13,[4, 92, 89],⟨areaIndex (1,2,3),true,(353467/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 89, 95, 1, 71],⟨areaIndex (2,5,9),true,(14193/100000)⟩⟩, .regular ⟨.polynomial 17,[76, 90, 73, 2, 7, 91, 5],⟨areaIndex (5,7,9),true,(67309/500000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 74, 1, 82, 91, 77, 70],⟨areaIndex (2,7,8),true,(53821/500000)⟩⟩, .regular ⟨.polynomial 8,[71, 57, 1],⟨areaIndex (3,5,7),false,(289861/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(289861/500000)⟩, ⟨areaIndex (2,7,8),true,(53821/500000)⟩, ⟨areaIndex (5,7,9),true,(67309/500000)⟩,
   ⟨areaIndex (2,5,9),true,(14193/100000)⟩, ⟨areaIndex (1,2,3),true,(353467/1000000)⟩, ⟨areaIndex (2,3,5),true,(353679/500000)⟩,
   ⟨areaIndex (2,5,7),true,(232159/1000000)⟩, ⟨areaIndex (3,8,9),false,(9191/15625)⟩, ⟨areaIndex (2,3,8),false,(644719/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(167467/1000000)⟩, ⟨areaIndex (5,8,9),true,(132883/1000000)⟩, ⟨areaIndex (2,5,8),true,(1503/10000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 10,[4],⟨areaIndex (1,2,5),true,(353467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 80, 85, 87, 6, 7],⟨areaIndex (2,5,8),true,(75359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[2, 81, 86, 88, 87, 4],⟨areaIndex (5,8,9),true,(2077/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[75, 5, 61, 90, 7, 2, 102],⟨areaIndex (1,2,7),true,(167989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[76, 1, 51, 90, 64, 97],⟨areaIndex (2,3,8),false,(644669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[77, 2, 52, 91, 77],⟨areaIndex (3,8,9),false,(588179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 82, 64, 90, 11, 4, 9],⟨areaIndex (2,5,7),true,(232823/1000000)⟩⟩, .regular ⟨.polynomial 12,[8, 86],⟨areaIndex (2,3,5),true,(176873/250000)⟩⟩,
   .regular ⟨.polynomial 13,[4, 105, 102],⟨areaIndex (1,2,3),true,(353989/1000000)⟩⟩, .regular ⟨.polynomial 15,[8, 102, 108, 1, 84],⟨areaIndex (2,5,9),true,(71087/500000)⟩⟩,
   .regular ⟨.polynomial 17,[89, 103, 86, 2, 7, 104, 5],⟨areaIndex (5,7,9),true,(26931/200000)⟩⟩, .regular ⟨.polynomial 6,[3, 87, 1, 95, 104, 90, 83],⟨areaIndex (2,7,8),true,(53843/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(53843/500000)⟩, ⟨areaIndex (5,7,9),true,(26931/200000)⟩, ⟨areaIndex (2,5,9),true,(71087/500000)⟩,
   ⟨areaIndex (1,2,3),true,(353989/1000000)⟩, ⟨areaIndex (2,3,5),true,(176873/250000)⟩, ⟨areaIndex (2,5,7),true,(232823/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(588179/1000000)⟩, ⟨areaIndex (2,3,8),false,(644669/1000000)⟩, ⟨areaIndex (1,2,7),true,(167989/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(2077/15625)⟩, ⟨areaIndex (2,5,8),true,(75359/500000)⟩, ⟨areaIndex (1,2,5),true,(353467/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 8,[84, 70, 1],⟨areaIndex (3,5,7),false,(115937/200000)⟩⟩, .regular ⟨.polynomial 10,[4],⟨areaIndex (1,2,5),true,(353989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 93, 98, 100, 6, 7],⟨areaIndex (2,5,8),true,(18857/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[2, 94, 99, 101, 100, 4],⟨areaIndex (5,8,9),true,(66471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[88, 5, 74, 103, 7, 2, 115],⟨areaIndex (1,2,7),true,(168151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[89, 1, 64, 103, 77, 110],⟨areaIndex (2,3,8),false,(322327/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[90, 2, 65, 104, 90],⟨areaIndex (3,8,9),false,(117633/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 95, 77, 103, 11, 4, 9],⟨areaIndex (2,5,7),true,(116517/500000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 99],⟨areaIndex (2,3,5),true,(44221/62500)⟩⟩, .regular ⟨.polynomial 13,[4, 118, 115],⟨areaIndex (1,2,3),true,(354151/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 115, 121, 1, 97],⟨areaIndex (2,5,9),true,(569/4000)⟩⟩, .regular ⟨.polynomial 17,[102, 116, 99, 2, 7, 117, 5],⟨areaIndex (5,7,9),true,(67333/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(67333/500000)⟩, ⟨areaIndex (2,5,9),true,(569/4000)⟩, ⟨areaIndex (1,2,3),true,(354151/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(44221/62500)⟩, ⟨areaIndex (2,5,7),true,(116517/500000)⟩, ⟨areaIndex (3,8,9),false,(117633/200000)⟩,
   ⟨areaIndex (2,3,8),false,(322327/500000)⟩, ⟨areaIndex (1,2,7),true,(168151/1000000)⟩, ⟨areaIndex (5,8,9),true,(66471/500000)⟩,
   ⟨areaIndex (2,5,8),true,(18857/125000)⟩, ⟨areaIndex (1,2,5),true,(353989/1000000)⟩, ⟨areaIndex (3,5,7),false,(115937/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 6,[3, 100, 1, 108, 117, 103, 96],⟨areaIndex (2,7,8),true,(107699/1000000)⟩⟩, .regular ⟨.polynomial 8,[97, 83, 1],⟨areaIndex (3,5,7),false,(289837/500000)⟩⟩,
   .regular ⟨.polynomial 10,[4],⟨areaIndex (1,2,5),true,(354151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 106, 111, 113, 6, 7],⟨areaIndex (2,5,8),true,(1509/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[2, 107, 112, 114, 113, 4],⟨areaIndex (5,8,9),true,(132947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[101, 5, 87, 116, 7, 2, 128],⟨areaIndex (1,2,7),true,(168201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[102, 1, 77, 116, 90, 123],⟨areaIndex (2,3,8),false,(80581/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[103, 2, 78, 117, 103],⟨areaIndex (3,8,9),false,(1838/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 108, 90, 116, 11, 4, 9],⟨areaIndex (2,5,7),true,(2331/10000)⟩⟩, .regular ⟨.polynomial 12,[8, 112],⟨areaIndex (2,3,5),true,(707549/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[4, 131, 128],⟨areaIndex (1,2,3),true,(354201/1000000)⟩⟩, .regular ⟨.polynomial 15,[8, 128, 134, 1, 110],⟨areaIndex (2,5,9),true,(142273/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(142273/1000000)⟩, ⟨areaIndex (1,2,3),true,(354201/1000000)⟩, ⟨areaIndex (2,3,5),true,(707549/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(2331/10000)⟩, ⟨areaIndex (3,8,9),false,(1838/3125)⟩, ⟨areaIndex (2,3,8),false,(80581/125000)⟩,
   ⟨areaIndex (1,2,7),true,(168201/1000000)⟩, ⟨areaIndex (5,8,9),true,(132947/1000000)⟩, ⟨areaIndex (2,5,8),true,(1509/10000)⟩,
   ⟨areaIndex (1,2,5),true,(354151/1000000)⟩, ⟨areaIndex (3,5,7),false,(289837/500000)⟩, ⟨areaIndex (2,7,8),true,(107699/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 17,[115, 129, 112, 2, 7, 130, 5],⟨areaIndex (5,7,9),true,(13467/100000)⟩⟩, .regular ⟨.polynomial 6,[3, 113, 1, 121, 130, 116, 109],⟨areaIndex (2,7,8),true,(107703/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[110, 96, 1],⟨areaIndex (3,5,7),false,(57967/100000)⟩⟩, .regular ⟨.polynomial 10,[4],⟨areaIndex (1,2,5),true,(354201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 119, 124, 126, 6, 7],⟨areaIndex (2,5,8),true,(75457/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[2, 120, 125, 127, 126, 4],⟨areaIndex (5,8,9),true,(33237/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[114, 5, 100, 129, 7, 2, 141],⟨areaIndex (1,2,7),true,(168217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[115, 1, 90, 129, 103, 136],⟨areaIndex (2,3,8),false,(644647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[116, 2, 91, 130, 116],⟨areaIndex (3,8,9),false,(588159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 121, 103, 129, 11, 4, 9],⟨areaIndex (2,5,7),true,(1457/6250)⟩⟩,
   .regular ⟨.polynomial 12,[8, 125],⟨areaIndex (2,3,5),true,(707553/1000000)⟩⟩, .regular ⟨.polynomial 13,[4, 144, 141],⟨areaIndex (1,2,3),true,(354217/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(354217/1000000)⟩, ⟨areaIndex (2,3,5),true,(707553/1000000)⟩, ⟨areaIndex (2,5,7),true,(1457/6250)⟩,
   ⟨areaIndex (3,8,9),false,(588159/1000000)⟩, ⟨areaIndex (2,3,8),false,(644647/1000000)⟩, ⟨areaIndex (1,2,7),true,(168217/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(33237/250000)⟩, ⟨areaIndex (2,5,8),true,(75457/500000)⟩, ⟨areaIndex (1,2,5),true,(354201/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(57967/100000)⟩, ⟨areaIndex (2,7,8),true,(107703/1000000)⟩, ⟨areaIndex (5,7,9),true,(13467/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 15,[8, 141, 147, 1, 123],⟨areaIndex (2,5,9),true,(142281/1000000)⟩⟩, .regular ⟨.polynomial 17,[128, 142, 125, 2, 7, 143, 5],⟨areaIndex (5,7,9),true,(134671/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 126, 1, 134, 143, 129, 122],⟨areaIndex (2,7,8),true,(21541/200000)⟩⟩, .regular ⟨.polynomial 8,[123, 109, 1],⟨areaIndex (3,5,7),false,(579669/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[4],⟨areaIndex (1,2,5),true,(354217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 132, 137, 139, 6, 7],⟨areaIndex (2,5,8),true,(75459/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[126, 4, 112, 141, 6, 1, 153],⟨areaIndex (1,2,7),true,(84111/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[10, 131, 113, 139, 8, 1, 6],⟨areaIndex (2,5,7),true,(233127/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 135],⟨areaIndex (2,3,5),true,(141511/200000)⟩⟩, .regular ⟨.polynomial 13,[2, 154, 151],⟨areaIndex (1,2,3),true,(177111/500000)⟩⟩,
   .regular ⟨.polynomial 20,[1, 137, 2, 144, 6],⟨areaIndex (2,5,8),true,(150919/1000000)⟩⟩, .regular ⟨.polynomial 21,[1, 9, 157, 149, 6, 117, 119],⟨areaIndex (1,7,9),true,(1537/10000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(1537/10000)⟩, ⟨areaIndex (2,5,8),true,(150919/1000000)⟩, ⟨areaIndex (1,2,3),true,(177111/500000)⟩,
   ⟨areaIndex (2,3,5),true,(141511/200000)⟩, ⟨areaIndex (2,5,7),true,(233127/1000000)⟩, ⟨areaIndex (1,2,7),true,(84111/500000)⟩,
   ⟨areaIndex (2,5,8),true,(75459/500000)⟩, ⟨areaIndex (1,2,5),true,(354217/1000000)⟩, ⟨areaIndex (3,5,7),false,(579669/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(21541/200000)⟩, ⟨areaIndex (5,7,9),true,(134671/1000000)⟩, ⟨areaIndex (2,5,9),true,(142281/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 22,[157, 0, 118],⟨areaIndex (1,3,9),true,(346467/1000000)⟩⟩, .regular ⟨.polynomial 23,[152, 2, 142],⟨areaIndex (2,4,5),true,(336919/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[4],⟨areaIndex (1,2,5),true,(177111/500000)⟩⟩, .regular ⟨.polynomial 11,[6],⟨areaIndex (3,4,5),false,(58489/200000)⟩⟩,
   .regular ⟨.polynomial 19,[2],⟨areaIndex (2,3,4),false,(663081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[125, 152, 9, 159, 103, 1],⟨areaIndex (4,5,7),false,(13359/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[138, 16, 124, 153, 8, 3, 165],⟨areaIndex (1,2,7),true,(168223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[1, 146, 147, 148, 155, 15],⟨areaIndex (3,5,8),false,(361713/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(361713/1000000)⟩, ⟨areaIndex (1,2,7),true,(168223/1000000)⟩, ⟨areaIndex (4,5,7),false,(13359/25000)⟩,
   ⟨areaIndex (2,3,4),false,(663081/1000000)⟩, ⟨areaIndex (3,4,5),false,(58489/200000)⟩, ⟨areaIndex (1,2,5),true,(177111/500000)⟩,
   ⟨areaIndex (2,4,5),true,(336919/1000000)⟩, ⟨areaIndex (1,3,9),true,(346467/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(177111/500000)⟩,
   ⟨areaIndex (1,2,7),true,(168223/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(346467/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(141499/500000)⟩, ⟨areaIndex (2,3,4),false,(663081/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(361713/1000000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,7,9),true,(99767/1000000)⟩, ⟨areaIndex (3,8,9),true,(285767/1000000)⟩, ⟨areaIndex (5,8,9),true,(33237/250000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmmppStage0
