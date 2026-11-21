module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rpmppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmppmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(62977/100000)), ((21139/200000),(589857/1000000)), ((498839/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((498839/1000000),(881577/1000000)), ((490093/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((52333/250000),(788577/1000000)), ((137423/500000),(184217/250000)), ((119693/1000000),(602577/1000000)), ((21537/40000),(907/1000)), ((71/100),(1)), ((119863/1000000),(11233/15625))]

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
   Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) false, Bracket.fact (5,8,9) false,
   Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(83629325271/100000000000)⟩, ⟨areaIndex (3,4,5),false,(35953533741/62500000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(375847831657/500000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(366214887211/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(26546466259/62500000000)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(133785112789/500000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (83629325271/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (35953533741/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (375847831657/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (366214887211/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (26546466259/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (133785112789/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .affine (2,4,5,8)

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .affine (3,4,5,8)

def clause4 : Clause := [(relation4.index facts true).getD []]

def terms5 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause5 : Clause := [(terms5.index facts).getD []]

theorem clause5_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause5).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms5 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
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

def relation8 : Relation := .fan (0,3,5) 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .fan (2,8,9) 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .fan (3,4,5) 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 8 0 2 3 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,4,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def terms15 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation16 : Relation := .fan (0,4,5) 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   clause5_holds S hs,
   clause6_holds S hs,
   clause7_holds S hs,
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   clause15_holds S hs,
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 17, 9],⟨areaIndex (2,5,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[24, 10, 20, 13, 2],⟨areaIndex (2,5,8),true,(180863/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[23, 11, 19, 14, 1],⟨areaIndex (3,4,8),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 1, 12],⟨areaIndex (2,4,8),false,(303857/500000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 16, 13],⟨areaIndex (3,4,5),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 5,[33],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 6,[1],⟨areaIndex (2,3,5),false,(712163/1000000)⟩⟩, .regular ⟨.polynomial 7,[26],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[11, 19, 33, 37, 38, 28, 23],⟨areaIndex (2,7,9),true,(116011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[11, 18, 7, 26, 33, 4],⟨areaIndex (3,4,8),true,(51793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,5, true⟩,[6, 18, 26, 28, 4, 38, 36],⟨areaIndex (0,5,7),true,(18741/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,3, true⟩,[12, 20, 23, 1, 16, 15],⟨areaIndex (0,3,8),false,(713969/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(713969/1000000)⟩, ⟨areaIndex (0,5,7),true,(18741/125000)⟩, ⟨areaIndex (3,4,8),true,(51793/500000)⟩,
   ⟨areaIndex (2,7,9),true,(116011/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(712163/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(287837/1000000)⟩, ⟨areaIndex (2,4,8),false,(303857/500000)⟩,
   ⟨areaIndex (3,4,8),true,(101837/1000000)⟩, ⟨areaIndex (2,5,8),true,(180863/1000000)⟩, ⟨areaIndex (2,5,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[13, 21, 24, 2, 4, 5],⟨areaIndex (2,3,8),false,(531367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[14, 22, 25, 3, 37, 15],⟨areaIndex (2,4,8),false,(577389/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[43, 3, 27],⟨areaIndex (0,3,5),true,(41991/125000)⟩⟩, .regular ⟨.polynomial 9,[31, 6, 21],⟨areaIndex (2,8,9),true,(302011/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 28, 25],⟨areaIndex (3,4,5),true,(144793/500000)⟩⟩, .regular ⟨.polynomial 11,[41, 26, 34, 0, 19],⟨areaIndex (3,4,8),true,(5207/50000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 27, 46, 30, 19],⟨areaIndex (0,5,8),true,(99413/1000000)⟩⟩, .regular ⟨.polynomial 13,[50, 26, 4, 35, 13, 30, 12],⟨areaIndex (0,7,8),true,(115243/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[47, 1, 29],⟨areaIndex (0,4,5),true,(285413/1000000)⟩⟩, .regular ⟨.polynomial 4,[3, 33, 30],⟨areaIndex (3,4,5),true,(14507/50000)⟩⟩,
   .support 15 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [6, 8] ⟨areaIndex (2,4,9),true,(131553/1000000)⟩, .regular ⟨.polynomial 5,[2],⟨areaIndex (0,2,5),true,(285413/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(285413/1000000)⟩, ⟨areaIndex (2,4,9),true,(131553/1000000)⟩, ⟨areaIndex (3,4,5),true,(14507/50000)⟩,
   ⟨areaIndex (0,4,5),true,(285413/1000000)⟩, ⟨areaIndex (0,7,8),true,(115243/1000000)⟩, ⟨areaIndex (0,5,8),true,(99413/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(5207/50000)⟩, ⟨areaIndex (3,4,5),true,(144793/500000)⟩, ⟨areaIndex (2,8,9),true,(302011/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(41991/125000)⟩, ⟨areaIndex (2,4,8),false,(577389/1000000)⟩, ⟨areaIndex (2,3,8),false,(531367/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 6,[2],⟨areaIndex (2,3,5),false,(35493/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[13, 36, 5, 54, 55, 45, 9],⟨areaIndex (2,7,9),true,(4809/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[13, 37, 42, 48, 2, 11, 7],⟨areaIndex (0,5,7),true,(173361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[29, 36, 25, 44, 51, 5],⟨areaIndex (3,4,8),true,(20863/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[29, 37, 40, 0, 13, 7],⟨areaIndex (0,5,8),true,(2009/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[30, 38, 41, 1, 21, 4],⟨areaIndex (2,3,8),false,(529809/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[59, 3, 43],⟨areaIndex (0,3,5),true,(359361/1000000)⟩⟩, .regular ⟨.polynomial 16,[58, 2, 40],⟨areaIndex (0,4,5),true,(5729/20000)⟩⟩,
   .regular ⟨.polynomial 9,[48, 6, 38],⟨areaIndex (2,8,9),true,(12249/40000)⟩⟩, .regular ⟨.polynomial 10,[5, 45, 42],⟨areaIndex (3,4,5),true,(58063/200000)⟩⟩,
   .regular ⟨.polynomial 11,[58, 43, 51, 0, 36],⟨areaIndex (3,4,8),true,(104371/1000000)⟩⟩, .regular ⟨.polynomial 17,[54, 49, 12, 1, 35],⟨areaIndex (2,3,4),true,(30711/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(30711/250000)⟩, ⟨areaIndex (3,4,8),true,(104371/1000000)⟩, ⟨areaIndex (3,4,5),true,(58063/200000)⟩,
   ⟨areaIndex (2,8,9),true,(12249/40000)⟩, ⟨areaIndex (0,4,5),true,(5729/20000)⟩, ⟨areaIndex (0,3,5),true,(359361/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(529809/1000000)⟩, ⟨areaIndex (0,5,8),true,(2009/20000)⟩, ⟨areaIndex (3,4,8),true,(20863/200000)⟩,
   ⟨areaIndex (0,5,7),true,(173361/1000000)⟩, ⟨areaIndex (2,7,9),true,(4809/40000)⟩, ⟨areaIndex (2,3,5),false,(35493/50000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 12,[5, 45, 4, 48, 37],⟨areaIndex (0,5,8),true,(52203/500000)⟩⟩, .regular ⟨.polynomial 13,[68, 44, 6, 53, 13, 48, 12],⟨areaIndex (0,7,8),true,(119527/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[65, 1, 47],⟨areaIndex (0,4,5),true,(145203/500000)⟩⟩, .regular ⟨.polynomial 4,[4, 51, 48],⟨areaIndex (3,4,5),true,(290371/1000000)⟩⟩,
   .support 15 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [7, 26] ⟨areaIndex (2,4,9),true,(133389/1000000)⟩, .regular ⟨.polynomial 5,[2],⟨areaIndex (0,2,5),true,(145203/500000)⟩⟩,
   .regular ⟨.polynomial 6,[2],⟨areaIndex (2,3,5),false,(709629/1000000)⟩⟩, .regular ⟨.polynomial 7,[7],⟨areaIndex (2,4,5),false,(219289/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[32, 55, 6, 73, 74, 64, 11],⟨areaIndex (2,7,9),true,(60387/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[15, 56, 61, 67, 3, 14, 8],⟨areaIndex (0,5,7),true,(181809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[2, 55, 44, 63, 10, 6],⟨areaIndex (3,4,8),true,(105383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[48, 56, 59, 0, 16, 8],⟨areaIndex (0,5,8),true,(21009/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(21009/200000)⟩, ⟨areaIndex (3,4,8),true,(105383/1000000)⟩, ⟨areaIndex (0,5,7),true,(181809/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(60387/500000)⟩, ⟨areaIndex (2,4,5),false,(219289/250000)⟩, ⟨areaIndex (2,3,5),false,(709629/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(145203/500000)⟩, ⟨areaIndex (2,4,9),true,(133389/1000000)⟩, ⟨areaIndex (3,4,5),true,(290371/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(145203/500000)⟩, ⟨areaIndex (0,7,8),true,(119527/1000000)⟩, ⟨areaIndex (0,5,8),true,(52203/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[49, 57, 60, 1, 40, 5],⟨areaIndex (2,3,8),false,(132413/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[50, 58, 61, 2, 13, 5],⟨areaIndex (2,4,8),false,(286841/500000)⟩⟩,
   .regular ⟨.polynomial 8,[79, 4, 63],⟨areaIndex (0,3,5),true,(367809/1000000)⟩⟩, .regular ⟨.polynomial 16,[78, 3, 60],⟨areaIndex (0,4,5),true,(58209/200000)⟩⟩,
   .regular ⟨.polynomial 9,[68, 7, 58],⟨areaIndex (2,8,9),true,(153387/500000)⟩⟩, .regular ⟨.polynomial 10,[6, 65, 62],⟨areaIndex (3,4,5),true,(291383/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[18, 63, 71, 0, 10],⟨areaIndex (3,4,8),true,(21141/200000)⟩⟩, .regular ⟨.polynomial 17,[74, 69, 14, 1, 55],⟨areaIndex (2,3,4),true,(123651/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 65, 4, 68, 57],⟨areaIndex (0,5,8),true,(53257/500000)⟩⟩, .regular ⟨.polynomial 13,[88, 64, 6, 73, 15, 68, 14],⟨areaIndex (0,7,8),true,(7583/62500)⟩⟩,
   .regular ⟨.polynomial 14,[85, 1, 67],⟨areaIndex (0,4,5),true,(146257/500000)⟩⟩, .regular ⟨.polynomial 4,[4, 71, 68],⟨areaIndex (3,4,5),true,(58341/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(58341/200000)⟩, ⟨areaIndex (0,4,5),true,(146257/500000)⟩, ⟨areaIndex (0,7,8),true,(7583/62500)⟩,
   ⟨areaIndex (0,5,8),true,(53257/500000)⟩, ⟨areaIndex (2,3,4),true,(123651/1000000)⟩, ⟨areaIndex (3,4,8),true,(21141/200000)⟩,
   ⟨areaIndex (3,4,5),true,(291383/1000000)⟩, ⟨areaIndex (2,8,9),true,(153387/500000)⟩, ⟨areaIndex (0,4,5),true,(58209/200000)⟩,
   ⟨areaIndex (0,3,5),true,(367809/1000000)⟩, ⟨areaIndex (2,4,8),false,(286841/500000)⟩, ⟨areaIndex (2,3,8),false,(132413/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.support 15 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [7, 10] ⟨areaIndex (2,4,9),true,(6737/50000)⟩, .regular ⟨.polynomial 5,[2],⟨areaIndex (0,2,5),true,(146257/500000)⟩⟩,
   .regular ⟨.polynomial 6,[2],⟨areaIndex (2,3,5),false,(141659/200000)⟩⟩, .regular ⟨.polynomial 7,[7],⟨areaIndex (2,4,5),false,(876349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[52, 75, 6, 93, 94, 84, 11],⟨areaIndex (2,7,9),true,(24169/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[16, 76, 81, 87, 3, 14, 8],⟨areaIndex (0,5,7),true,(185053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[2, 75, 64, 83, 10, 6],⟨areaIndex (3,4,8),true,(105991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[68, 76, 79, 0, 16, 8],⟨areaIndex (0,5,8),true,(1668/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[69, 77, 80, 1, 60, 5],⟨areaIndex (2,3,8),false,(423/800)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[70, 78, 81, 2, 13, 5],⟨areaIndex (2,4,8),false,(286503/500000)⟩⟩,
   .regular ⟨.polynomial 8,[99, 4, 83],⟨areaIndex (0,3,5),true,(371053/1000000)⟩⟩, .regular ⟨.polynomial 16,[98, 3, 80],⟨areaIndex (0,4,5),true,(18297/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(18297/62500)⟩, ⟨areaIndex (0,3,5),true,(371053/1000000)⟩, ⟨areaIndex (2,4,8),false,(286503/500000)⟩,
   ⟨areaIndex (2,3,8),false,(423/800)⟩, ⟨areaIndex (0,5,8),true,(1668/15625)⟩, ⟨areaIndex (3,4,8),true,(105991/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(185053/1000000)⟩, ⟨areaIndex (2,7,9),true,(24169/200000)⟩, ⟨areaIndex (2,4,5),false,(876349/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(141659/200000)⟩, ⟨areaIndex (0,2,5),true,(146257/500000)⟩, ⟨areaIndex (2,4,9),true,(6737/50000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 9,[88, 7, 78],⟨areaIndex (2,8,9),true,(61369/200000)⟩⟩, .regular ⟨.polynomial 10,[6, 85, 82],⟨areaIndex (3,4,5),true,(291991/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[18, 83, 91, 0, 10],⟨areaIndex (3,4,8),true,(53041/500000)⟩⟩, .regular ⟨.polynomial 17,[94, 89, 14, 1, 75],⟨areaIndex (2,3,4),true,(6211/50000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 85, 4, 88, 77],⟨areaIndex (0,5,8),true,(21463/200000)⟩⟩, .regular ⟨.polynomial 13,[108, 84, 6, 93, 15, 88, 14],⟨areaIndex (0,7,8),true,(122259/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[105, 1, 87],⟨areaIndex (0,4,5),true,(58663/200000)⟩⟩, .regular ⟨.polynomial 4,[4, 91, 88],⟨areaIndex (3,4,5),true,(146041/500000)⟩⟩,
   .support 15 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [7, 10] ⟨areaIndex (2,4,9),true,(67487/500000)⟩, .regular ⟨.polynomial 5,[2],⟨areaIndex (0,2,5),true,(58663/200000)⟩⟩,
   .regular ⟨.polynomial 6,[2],⟨areaIndex (2,3,5),false,(353959/500000)⟩⟩, .regular ⟨.polynomial 7,[7],⟨areaIndex (2,4,5),false,(43789/50000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(43789/50000)⟩, ⟨areaIndex (2,3,5),false,(353959/500000)⟩, ⟨areaIndex (0,2,5),true,(58663/200000)⟩,
   ⟨areaIndex (2,4,9),true,(67487/500000)⟩, ⟨areaIndex (3,4,5),true,(146041/500000)⟩, ⟨areaIndex (0,4,5),true,(58663/200000)⟩,
   ⟨areaIndex (0,7,8),true,(122259/1000000)⟩, ⟨areaIndex (0,5,8),true,(21463/200000)⟩, ⟨areaIndex (2,3,4),true,(6211/50000)⟩,
   ⟨areaIndex (3,4,8),true,(53041/500000)⟩, ⟨areaIndex (3,4,5),true,(291991/1000000)⟩, ⟨areaIndex (2,8,9),true,(61369/200000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[72, 95, 6, 113, 114, 104, 11],⟨areaIndex (2,7,9),true,(60427/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[16, 96, 101, 107, 3, 14, 8],⟨areaIndex (0,5,7),true,(186417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[2, 95, 84, 103, 10, 6],⟨areaIndex (3,4,8),true,(332/3125)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[88, 96, 99, 0, 16, 8],⟨areaIndex (0,5,8),true,(53703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[89, 97, 100, 1, 80, 5],⟨areaIndex (2,3,8),false,(105699/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[90, 98, 101, 2, 13, 5],⟨areaIndex (2,4,8),false,(572529/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[119, 4, 103],⟨areaIndex (0,3,5),true,(372417/1000000)⟩⟩, .regular ⟨.polynomial 16,[118, 3, 100],⟨areaIndex (0,4,5),true,(146703/500000)⟩⟩,
   .regular ⟨.polynomial 9,[108, 7, 98],⟨areaIndex (2,8,9),true,(153427/500000)⟩⟩, .regular ⟨.polynomial 10,[6, 105, 102],⟨areaIndex (3,4,5),true,(3653/12500)⟩⟩,
   .regular ⟨.polynomial 11,[18, 103, 111, 0, 10],⟨areaIndex (3,4,8),true,(10629/100000)⟩⟩, .regular ⟨.polynomial 17,[114, 109, 14, 1, 95],⟨areaIndex (2,3,4),true,(62171/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(62171/500000)⟩, ⟨areaIndex (3,4,8),true,(10629/100000)⟩, ⟨areaIndex (3,4,5),true,(3653/12500)⟩,
   ⟨areaIndex (2,8,9),true,(153427/500000)⟩, ⟨areaIndex (0,4,5),true,(146703/500000)⟩, ⟨areaIndex (0,3,5),true,(372417/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(572529/1000000)⟩, ⟨areaIndex (2,3,8),false,(105699/200000)⟩, ⟨areaIndex (0,5,8),true,(53703/500000)⟩,
   ⟨areaIndex (3,4,8),true,(332/3125)⟩, ⟨areaIndex (0,5,7),true,(186417/1000000)⟩, ⟨areaIndex (2,7,9),true,(60427/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 12,[5, 105, 4, 108, 97],⟨areaIndex (0,5,8),true,(107641/1000000)⟩⟩, .regular ⟨.polynomial 13,[128, 104, 6, 113, 15, 108, 14],⟨areaIndex (0,7,8),true,(7663/62500)⟩⟩,
   .regular ⟨.polynomial 14,[125, 1, 107],⟨areaIndex (0,4,5),true,(293641/1000000)⟩⟩, .regular ⟨.polynomial 4,[4, 111, 108],⟨areaIndex (3,4,5),true,(29229/100000)⟩⟩,
   .support 15 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [7, 10] ⟨areaIndex (2,4,9),true,(135121/1000000)⟩, .regular ⟨.polynomial 5,[2],⟨areaIndex (0,2,5),true,(293641/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[2],⟨areaIndex (2,3,5),false,(70771/100000)⟩⟩, .regular ⟨.polynomial 7,[7],⟨areaIndex (2,4,5),false,(437829/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[92, 115, 6, 133, 134, 124, 11],⟨areaIndex (2,7,9),true,(15107/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[16, 116, 121, 127, 3, 14, 8],⟨areaIndex (0,5,7),true,(46741/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[2, 115, 104, 123, 10, 6],⟨areaIndex (3,4,8),true,(53167/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[108, 116, 119, 0, 16, 8],⟨areaIndex (0,5,8),true,(107679/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(107679/1000000)⟩, ⟨areaIndex (3,4,8),true,(53167/500000)⟩, ⟨areaIndex (0,5,7),true,(46741/250000)⟩,
   ⟨areaIndex (2,7,9),true,(15107/125000)⟩, ⟨areaIndex (2,4,5),false,(437829/500000)⟩, ⟨areaIndex (2,3,5),false,(70771/100000)⟩,
   ⟨areaIndex (0,2,5),true,(293641/1000000)⟩, ⟨areaIndex (2,4,9),true,(135121/1000000)⟩, ⟨areaIndex (3,4,5),true,(29229/100000)⟩,
   ⟨areaIndex (0,4,5),true,(293641/1000000)⟩, ⟨areaIndex (0,7,8),true,(7663/62500)⟩, ⟨areaIndex (0,5,8),true,(107641/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[109, 117, 120, 1, 100, 5],⟨areaIndex (2,3,8),false,(264177/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[110, 118, 121, 2, 13, 5],⟨areaIndex (2,4,8),false,(286213/500000)⟩⟩,
   .regular ⟨.polynomial 8,[139, 4, 123],⟨areaIndex (0,3,5),true,(93241/250000)⟩⟩, .regular ⟨.polynomial 16,[138, 3, 120],⟨areaIndex (0,4,5),true,(293679/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[128, 7, 118],⟨areaIndex (2,8,9),true,(38357/125000)⟩⟩, .regular ⟨.polynomial 10,[6, 125, 122],⟨areaIndex (3,4,5),true,(146167/500000)⟩⟩,
   .regular ⟨.polynomial 11,[18, 123, 131, 0, 10],⟨areaIndex (3,4,8),true,(26587/250000)⟩⟩, .regular ⟨.polynomial 17,[134, 129, 14, 1, 115],⟨areaIndex (2,3,4),true,(124409/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 125, 4, 128, 117],⟨areaIndex (0,5,8),true,(53887/500000)⟩⟩, .regular ⟨.polynomial 14,[144, 0, 126],⟨areaIndex (0,4,5),true,(146887/500000)⟩⟩,
   .regular ⟨.polynomial 4,[3, 130, 127],⟨areaIndex (3,4,5),true,(73087/250000)⟩⟩, .support 15 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [6, 9] ⟨areaIndex (2,4,9),true,(8447/62500)⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(8447/62500)⟩, ⟨areaIndex (3,4,5),true,(73087/250000)⟩, ⟨areaIndex (0,4,5),true,(146887/500000)⟩,
   ⟨areaIndex (0,5,8),true,(53887/500000)⟩, ⟨areaIndex (2,3,4),true,(124409/1000000)⟩, ⟨areaIndex (3,4,8),true,(26587/250000)⟩,
   ⟨areaIndex (3,4,5),true,(146167/500000)⟩, ⟨areaIndex (2,8,9),true,(38357/125000)⟩, ⟨areaIndex (0,4,5),true,(293679/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(93241/250000)⟩, ⟨areaIndex (2,4,8),false,(286213/500000)⟩, ⟨areaIndex (2,3,8),false,(264177/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 5,[2],⟨areaIndex (0,2,5),true,(146887/500000)⟩⟩, .regular ⟨.polynomial 6,[2],⟨areaIndex (2,3,5),false,(176913/250000)⟩⟩,
   .regular ⟨.polynomial 7,[6],⟨areaIndex (2,4,5),false,(875591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[14, 134, 139, 145, 2, 12, 6],⟨areaIndex (0,5,7),true,(187191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[1, 133, 122, 141, 8, 5],⟨areaIndex (3,4,8),true,(1662/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[126, 134, 137, 0, 14, 7],⟨areaIndex (0,5,8),true,(107789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[127, 135, 138, 1, 118, 4],⟨areaIndex (2,3,8),false,(105663/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[128, 136, 139, 2, 11, 4],⟨areaIndex (2,4,8),false,(57237/100000)⟩⟩,
   .regular ⟨.polynomial 8,[157, 4, 141],⟨areaIndex (0,3,5),true,(373191/1000000)⟩⟩, .regular ⟨.polynomial 16,[156, 3, 138],⟨areaIndex (0,4,5),true,(293789/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 142, 139],⟨areaIndex (3,4,5),true,(18273/62500)⟩⟩, .regular ⟨.polynomial 11,[15, 140, 148, 0, 8],⟨areaIndex (3,4,8),true,(53187/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(53187/500000)⟩, ⟨areaIndex (3,4,5),true,(18273/62500)⟩, ⟨areaIndex (0,4,5),true,(293789/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(373191/1000000)⟩, ⟨areaIndex (2,4,8),false,(57237/100000)⟩, ⟨areaIndex (2,3,8),false,(105663/200000)⟩,
   ⟨areaIndex (0,5,8),true,(107789/1000000)⟩, ⟨areaIndex (3,4,8),true,(1662/15625)⟩, ⟨areaIndex (0,5,7),true,(187191/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(875591/1000000)⟩, ⟨areaIndex (2,3,5),false,(176913/250000)⟩, ⟨areaIndex (0,2,5),true,(146887/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 17,[151, 146, 12, 1, 132],⟨areaIndex (2,3,4),true,(4977/40000)⟩⟩, .regular ⟨.polynomial 12,[4, 142, 3, 145, 134],⟨areaIndex (0,5,8),true,(26957/250000)⟩⟩,
   .regular ⟨.polynomial 14,[161, 0, 143],⟨areaIndex (0,4,5),true,(73457/250000)⟩⟩, .regular ⟨.polynomial 4,[3, 147, 144],⟨areaIndex (3,4,5),true,(146187/500000)⟩⟩,
   .support 15 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [23, 8] ⟨areaIndex (2,4,9),true,(135169/1000000)⟩, .regular ⟨.polynomial 5,[2],⟨areaIndex (0,2,5),true,(73457/250000)⟩⟩,
   .regular ⟨.polynomial 6,[2],⟨areaIndex (2,3,5),false,(353813/500000)⟩⟩, .regular ⟨.polynomial 7,[6],⟨areaIndex (2,4,5),false,(35023/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[13, 151, 156, 162, 2, 11, 6],⟨areaIndex (0,5,7),true,(93641/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[1, 150, 139, 158, 8, 5],⟨areaIndex (3,4,8),true,(5319/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[143, 151, 154, 0, 13, 7],⟨areaIndex (0,5,8),true,(53917/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[144, 152, 155, 1, 135, 4],⟨areaIndex (2,3,8),false,(528297/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(528297/1000000)⟩, ⟨areaIndex (0,5,8),true,(53917/500000)⟩, ⟨areaIndex (3,4,8),true,(5319/50000)⟩,
   ⟨areaIndex (0,5,7),true,(93641/500000)⟩, ⟨areaIndex (2,4,5),false,(35023/40000)⟩, ⟨areaIndex (2,3,5),false,(353813/500000)⟩,
   ⟨areaIndex (0,2,5),true,(73457/250000)⟩, ⟨areaIndex (2,4,9),true,(135169/1000000)⟩, ⟨areaIndex (3,4,5),true,(146187/500000)⟩,
   ⟨areaIndex (0,4,5),true,(73457/250000)⟩, ⟨areaIndex (0,5,8),true,(26957/250000)⟩, ⟨areaIndex (2,3,4),true,(4977/40000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[145, 153, 156, 2, 11, 4],⟨areaIndex (2,4,8),false,(572357/1000000)⟩⟩, .regular ⟨.polynomial 8,[174, 4, 158],⟨areaIndex (0,3,5),true,(186641/500000)⟩⟩,
   .regular ⟨.polynomial 16,[173, 3, 155],⟨areaIndex (0,4,5),true,(146917/500000)⟩⟩, .regular ⟨.polynomial 10,[5, 159, 156],⟨areaIndex (3,4,5),true,(14619/50000)⟩⟩,
   .regular ⟨.polynomial 11,[15, 157, 165, 0, 8],⟨areaIndex (3,4,8),true,(53191/500000)⟩⟩, .regular ⟨.polynomial 17,[168, 163, 12, 1, 149],⟨areaIndex (2,3,4),true,(124433/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 159, 3, 162, 151],⟨areaIndex (0,5,8),true,(2157/20000)⟩⟩, .regular ⟨.polynomial 14,[178, 0, 160],⟨areaIndex (0,4,5),true,(5877/20000)⟩⟩,
   .regular ⟨.polynomial 4,[3, 164, 161],⟨areaIndex (3,4,5),true,(146191/500000)⟩⟩, .support 15 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [40, 8] ⟨areaIndex (2,4,9),true,(135173/1000000)⟩,
   .regular ⟨.polynomial 5,[2],⟨areaIndex (0,2,5),true,(5877/20000)⟩⟩, .regular ⟨.polynomial 6,[2],⟨areaIndex (2,3,5),false,(353809/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(353809/500000)⟩, ⟨areaIndex (0,2,5),true,(5877/20000)⟩, ⟨areaIndex (2,4,9),true,(135173/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(146191/500000)⟩, ⟨areaIndex (0,4,5),true,(5877/20000)⟩, ⟨areaIndex (0,5,8),true,(2157/20000)⟩,
   ⟨areaIndex (2,3,4),true,(124433/1000000)⟩, ⟨areaIndex (3,4,8),true,(53191/500000)⟩, ⟨areaIndex (3,4,5),true,(14619/50000)⟩,
   ⟨areaIndex (0,4,5),true,(146917/500000)⟩, ⟨areaIndex (0,3,5),true,(186641/500000)⟩, ⟨areaIndex (2,4,8),false,(572357/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 7,[6],⟨areaIndex (2,4,5),false,(875567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[13, 168, 173, 179, 2, 11, 6],⟨areaIndex (0,5,7),true,(93659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[1, 167, 156, 175, 8, 5],⟨areaIndex (3,4,8),true,(6649/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[160, 168, 171, 0, 13, 7],⟨areaIndex (0,5,8),true,(107853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[161, 169, 172, 1, 152, 4],⟨areaIndex (2,3,8),false,(132073/250000)⟩⟩, .regular ⟨.polynomial 8,[190, 3, 174],⟨areaIndex (0,3,5),true,(186659/500000)⟩⟩,
   .regular ⟨.polynomial 16,[189, 2, 171],⟨areaIndex (0,4,5),true,(293853/1000000)⟩⟩, .regular ⟨.polynomial 10,[4, 175, 172],⟨areaIndex (3,4,5),true,(9137/31250)⟩⟩,
   .regular ⟨.polynomial 18,[187, 178, 184, 0, 156],⟨areaIndex (3,5,9),true,(4359/20000)⟩⟩, .regular ⟨.polynomial 11,[15, 174, 182, 1, 8],⟨areaIndex (3,4,8),true,(21277/200000)⟩⟩,
   .regular ⟨.polynomial 17,[185, 180, 12, 2, 166],⟨areaIndex (2,3,4),true,(24887/200000)⟩⟩, .regular ⟨.polynomial 12,[5, 176, 4, 179, 168],⟨areaIndex (0,5,8),true,(107859/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(107859/1000000)⟩, ⟨areaIndex (2,3,4),true,(24887/200000)⟩, ⟨areaIndex (3,4,8),true,(21277/200000)⟩,
   ⟨areaIndex (3,5,9),true,(4359/20000)⟩, ⟨areaIndex (3,4,5),true,(9137/31250)⟩, ⟨areaIndex (0,4,5),true,(293853/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(186659/500000)⟩, ⟨areaIndex (2,3,8),false,(132073/250000)⟩, ⟨areaIndex (0,5,8),true,(107853/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(6649/62500)⟩, ⟨areaIndex (0,5,7),true,(93659/500000)⟩, ⟨areaIndex (2,4,5),false,(875567/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 14,[195, 0, 177],⟨areaIndex (0,4,5),true,(293859/1000000)⟩⟩, .regular ⟨.polynomial 4,[3, 181, 178],⟨areaIndex (3,4,5),true,(58477/200000)⟩⟩,
   .regular ⟨.polynomial 5,[1],⟨areaIndex (0,2,5),true,(293859/1000000)⟩⟩, .regular ⟨.polynomial 7,[4],⟨areaIndex (2,4,5),false,(175113/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[11, 183, 188, 194, 1, 10, 4],⟨areaIndex (0,5,7),true,(187333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[1, 182, 171, 190, 6, 3],⟨areaIndex (3,4,8),true,(53193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[175, 183, 186, 0, 12, 5],⟨areaIndex (0,5,8),true,(5393/50000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(5393/50000)⟩, ⟨areaIndex (3,4,8),true,(53193/500000)⟩, ⟨areaIndex (0,5,7),true,(187333/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(175113/200000)⟩, ⟨areaIndex (0,2,5),true,(293859/1000000)⟩, ⟨areaIndex (3,4,5),true,(58477/200000)⟩,
   ⟨areaIndex (0,4,5),true,(293859/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(186659/500000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(187333/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(5393/50000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(4359/20000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hsub : exported.all (state14.contains) = true := by decide +kernel
  intro e he
  exact hb15 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmppmStage1
