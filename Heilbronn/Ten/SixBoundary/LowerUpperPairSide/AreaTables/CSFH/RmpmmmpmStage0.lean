module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpmmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((206651/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(87531/100000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(881851/1000000)), ((119863/1000000),(683183/1000000)), ((21133/200000),(33239/40000)), ((264237/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(374243/500000))]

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
   Bracket.fact (3,5,8) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(393939/1000000)⟩, ⟨areaIndex (2,4,9),false,(408468766501/500000000000)⟩, ⟨areaIndex (2,3,4),false,(865697549/1000000000)⟩,
   ⟨areaIndex (1,4,5),false,(87531/100000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(606061/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (393939/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (408468766501/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (87531/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 3 5 0 4 8 9

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .affine (2,4,5,8)

def clause6 : Clause := [(relation6.index facts true).getD []]

def terms7 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause7 : Clause := [(terms7.index facts).getD []]

theorem clause7_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause7).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms7 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms7,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms8 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause8 : Clause := [(terms8.index facts).getD []]

theorem clause8_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause8).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms9 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause9 : Clause := [(terms9.index facts).getD []]

theorem clause9_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause9).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation10 : Relation := .fan (1,2,3) 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .fan (2,3,4) 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .fan (2,4,5) 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (1,2,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (4,5,7) 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 4 7 1 2 3 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   clause7_holds S hs,
   clause8_holds S hs,
   clause9_holds S hs,
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[29, 24, 28, 25, 4],⟨areaIndex (3,5,7),true,(162431/1000000)⟩⟩, .regular ⟨.polynomial 1,[26, 14, 23, 17, 3],⟨areaIndex (3,5,9),true,(2377/25000)⟩⟩,
   .regular ⟨.polynomial 2,[37, 18, 36, 31, 5],⟨areaIndex (0,3,5),true,(23509/250000)⟩⟩, .regular ⟨.polynomial 3,[32, 13, 30, 15, 3],⟨areaIndex (1,5,8),true,(168029/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[29, 14, 25, 16, 4],⟨areaIndex (2,5,8),true,(104471/500000)⟩⟩, .regular ⟨.polynomial 5,[38, 3, 13, 2, 37, 17, 5],⟨areaIndex (0,8,9),true,(110511/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[25, 1, 16],⟨areaIndex (2,4,5),true,(197471/500000)⟩⟩, .regular ⟨.polynomial 7,[38],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 8,[24],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 9,[2],⟨areaIndex (2,3,4),false,(302529/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[15, 18, 4, 43, 16, 11],⟨areaIndex (2,8,9),false,(358813/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[1, 26, 31, 35, 36, 4],⟨areaIndex (2,5,7),true,(76929/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(76929/500000)⟩, ⟨areaIndex (2,8,9),false,(358813/500000)⟩, ⟨areaIndex (2,3,4),false,(302529/500000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(197471/500000)⟩,
   ⟨areaIndex (0,8,9),true,(110511/1000000)⟩, ⟨areaIndex (2,5,8),true,(104471/500000)⟩, ⟨areaIndex (1,5,8),true,(168029/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(23509/250000)⟩, ⟨areaIndex (3,5,9),true,(2377/25000)⟩, ⟨areaIndex (3,5,7),true,(162431/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[3, 11, 0, 36, 43, 4],⟨areaIndex (1,2,7),true,(23881/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[2, 20, 30, 31, 39, 27, 26],⟨areaIndex (3,4,7),true,(7319/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[14, 24, 26, 28, 39, 7],⟨areaIndex (2,5,8),true,(236313/1000000)⟩⟩, .regular ⟨.polynomial 10,[2, 43, 39],⟨areaIndex (1,2,3),true,(70381/250000)⟩⟩,
   .regular ⟨.polynomial 11,[40, 36, 2],⟨areaIndex (2,3,4),true,(4736/15625)⟩⟩, .regular ⟨.polynomial 12,[36, 2, 27],⟨areaIndex (2,4,5),true,(422313/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[2, 6, 10, 42, 9],⟨areaIndex (1,2,7),true,(96063/1000000)⟩⟩, .regular ⟨.polynomial 4,[44, 29, 1, 31, 19],⟨areaIndex (2,5,8),true,(9711/40000)⟩⟩,
   .regular ⟨.polynomial 14,[1, 48, 44],⟨areaIndex (1,2,3),true,(282063/1000000)⟩⟩, .regular ⟨.polynomial 6,[40, 1, 31],⟨areaIndex (2,4,5),true,(17151/40000)⟩⟩,
   .regular ⟨.polynomial 7,[1],⟨areaIndex (1,2,5),true,(282063/1000000)⟩⟩, .regular ⟨.polynomial 9,[1],⟨areaIndex (2,3,4),false,(22849/40000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(22849/40000)⟩, ⟨areaIndex (1,2,5),true,(282063/1000000)⟩, ⟨areaIndex (2,4,5),true,(17151/40000)⟩,
   ⟨areaIndex (1,2,3),true,(282063/1000000)⟩, ⟨areaIndex (2,5,8),true,(9711/40000)⟩, ⟨areaIndex (1,2,7),true,(96063/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(422313/1000000)⟩, ⟨areaIndex (2,3,4),true,(4736/15625)⟩, ⟨areaIndex (1,2,3),true,(70381/250000)⟩,
   ⟨areaIndex (2,5,8),true,(236313/1000000)⟩, ⟨areaIndex (3,4,7),true,(7319/62500)⟩, ⟨areaIndex (1,2,7),true,(23881/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[0, 10, 44, 48, 49, 2],⟨areaIndex (2,5,7),true,(168479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[16, 24, 0, 49, 4, 2],⟨areaIndex (1,2,7),true,(102293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[15, 33, 43, 44, 9, 40, 39],⟨areaIndex (3,4,7),true,(30057/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[27, 37, 39, 41, 52, 5],⟨areaIndex (2,5,8),true,(244301/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 56, 52],⟨areaIndex (1,2,3),true,(288293/1000000)⟩⟩, .regular ⟨.polynomial 11,[53, 49, 2],⟨areaIndex (2,3,4),true,(76557/250000)⟩⟩,
   .regular ⟨.polynomial 12,[49, 2, 40],⟨areaIndex (2,4,5),true,(430301/1000000)⟩⟩, .regular ⟨.polynomial 13,[2, 6, 8, 55, 22],⟨areaIndex (1,2,7),true,(103749/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[57, 42, 1, 44, 32],⟨areaIndex (2,5,8),true,(244661/1000000)⟩⟩, .regular ⟨.polynomial 14,[1, 61, 57],⟨areaIndex (1,2,3),true,(289749/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[53, 1, 44],⟨areaIndex (2,4,5),true,(430661/1000000)⟩⟩, .regular ⟨.polynomial 7,[1],⟨areaIndex (1,2,5),true,(289749/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(289749/1000000)⟩, ⟨areaIndex (2,4,5),true,(430661/1000000)⟩, ⟨areaIndex (1,2,3),true,(289749/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(244661/1000000)⟩, ⟨areaIndex (1,2,7),true,(103749/1000000)⟩, ⟨areaIndex (2,4,5),true,(430301/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(76557/250000)⟩, ⟨areaIndex (1,2,3),true,(288293/1000000)⟩, ⟨areaIndex (2,5,8),true,(244301/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(30057/250000)⟩, ⟨areaIndex (1,2,7),true,(102293/1000000)⟩, ⟨areaIndex (2,5,7),true,(168479/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 9,[1],⟨areaIndex (2,3,4),false,(569339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[0, 10, 57, 61, 62, 2],⟨areaIndex (2,5,7),true,(33869/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[29, 37, 0, 62, 4, 2],⟨areaIndex (1,2,7),true,(26357/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[28, 46, 56, 57, 9, 53, 52],⟨areaIndex (3,4,7),true,(120633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[40, 50, 52, 54, 65, 5],⟨areaIndex (2,5,8),true,(122373/500000)⟩⟩, .regular ⟨.polynomial 10,[2, 69, 65],⟨areaIndex (1,2,3),true,(72857/250000)⟩⟩,
   .regular ⟨.polynomial 11,[66, 62, 2],⟨areaIndex (2,3,4),true,(306633/1000000)⟩⟩, .regular ⟨.polynomial 12,[62, 2, 53],⟨areaIndex (2,4,5),true,(215373/500000)⟩⟩,
   .regular ⟨.polynomial 13,[2, 6, 8, 68, 35],⟨areaIndex (1,2,7),true,(105823/1000000)⟩⟩, .regular ⟨.polynomial 4,[70, 55, 1, 57, 45],⟨areaIndex (2,5,8),true,(122383/500000)⟩⟩,
   .regular ⟨.polynomial 14,[1, 74, 70],⟨areaIndex (1,2,3),true,(291823/1000000)⟩⟩, .regular ⟨.polynomial 6,[66, 1, 57],⟨areaIndex (2,4,5),true,(215383/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(215383/500000)⟩, ⟨areaIndex (1,2,3),true,(291823/1000000)⟩, ⟨areaIndex (2,5,8),true,(122383/500000)⟩,
   ⟨areaIndex (1,2,7),true,(105823/1000000)⟩, ⟨areaIndex (2,4,5),true,(215373/500000)⟩, ⟨areaIndex (2,3,4),true,(306633/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(72857/250000)⟩, ⟨areaIndex (2,5,8),true,(122373/500000)⟩, ⟨areaIndex (3,4,7),true,(120633/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(26357/250000)⟩, ⟨areaIndex (2,5,7),true,(33869/200000)⟩, ⟨areaIndex (2,3,4),false,(569339/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 7,[1],⟨areaIndex (1,2,5),true,(291823/1000000)⟩⟩, .regular ⟨.polynomial 9,[1],⟨areaIndex (2,3,4),false,(284617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[0, 10, 70, 74, 75, 2],⟨areaIndex (2,5,7),true,(84697/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[42, 50, 0, 75, 4, 2],⟨areaIndex (1,2,7),true,(106203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[41, 59, 69, 70, 9, 66, 65],⟨areaIndex (3,4,7),true,(24137/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[53, 63, 65, 67, 78, 5],⟨areaIndex (2,5,8),true,(244771/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 82, 78],⟨areaIndex (1,2,3),true,(292203/1000000)⟩⟩, .regular ⟨.polynomial 11,[79, 75, 2],⟨areaIndex (2,3,4),true,(61337/200000)⟩⟩,
   .regular ⟨.polynomial 12,[75, 2, 66],⟨areaIndex (2,4,5),true,(430771/1000000)⟩⟩, .regular ⟨.polynomial 13,[2, 6, 8, 81, 48],⟨areaIndex (1,2,7),true,(26573/250000)⟩⟩,
   .regular ⟨.polynomial 1,[83, 71, 80, 74, 8],⟨areaIndex (3,5,9),true,(144599/1000000)⟩⟩, .regular ⟨.polynomial 4,[84, 69, 2, 71, 59],⟨areaIndex (2,5,8),true,(61193/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(61193/250000)⟩, ⟨areaIndex (3,5,9),true,(144599/1000000)⟩, ⟨areaIndex (1,2,7),true,(26573/250000)⟩,
   ⟨areaIndex (2,4,5),true,(430771/1000000)⟩, ⟨areaIndex (2,3,4),true,(61337/200000)⟩, ⟨areaIndex (1,2,3),true,(292203/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(244771/1000000)⟩, ⟨areaIndex (3,4,7),true,(24137/200000)⟩, ⟨areaIndex (1,2,7),true,(106203/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(84697/500000)⟩, ⟨areaIndex (2,3,4),false,(284617/500000)⟩, ⟨areaIndex (1,2,5),true,(291823/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 14,[2, 88, 84],⟨areaIndex (1,2,3),true,(73073/250000)⟩⟩, .regular ⟨.polynomial 6,[80, 1, 71],⟨areaIndex (2,4,5),true,(107693/250000)⟩⟩,
   .regular ⟨.polynomial 7,[1],⟨areaIndex (1,2,5),true,(73073/250000)⟩⟩, .regular ⟨.polynomial 9,[1],⟨areaIndex (2,3,4),false,(142307/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[68, 88, 92, 6, 60, 4, 76],⟨areaIndex (5,7,8),true,(1928/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[1, 12, 85, 89, 90, 3],⟨areaIndex (2,5,7),true,(42349/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[2, 13, 86, 90, 57, 82],⟨areaIndex (3,5,7),false,(17593/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[58, 66, 1, 91, 6, 4],⟨areaIndex (1,2,7),true,(53187/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[57, 75, 85, 86, 12, 82, 81],⟨areaIndex (3,4,7),true,(30173/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[69, 79, 81, 83, 5, 60],⟨areaIndex (2,3,8),false,(514959/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 98, 94],⟨areaIndex (1,2,3),true,(146187/500000)⟩⟩, .regular ⟨.polynomial 11,[95, 91, 2],⟨areaIndex (2,3,4),true,(76673/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(76673/250000)⟩, ⟨areaIndex (1,2,3),true,(146187/500000)⟩, ⟨areaIndex (2,3,8),false,(514959/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(30173/250000)⟩, ⟨areaIndex (1,2,7),true,(53187/500000)⟩, ⟨areaIndex (3,5,7),false,(17593/40000)⟩,
   ⟨areaIndex (2,5,7),true,(42349/250000)⟩, ⟨areaIndex (5,7,8),true,(1928/15625)⟩, ⟨areaIndex (2,3,4),false,(142307/250000)⟩,
   ⟨areaIndex (1,2,5),true,(73073/250000)⟩, ⟨areaIndex (2,4,5),true,(107693/250000)⟩, ⟨areaIndex (1,2,3),true,(73073/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 15,[82, 81, 7],⟨areaIndex (4,5,7),true,(19337/62500)⟩⟩, .regular ⟨.polynomial 13,[2, 7, 10, 97, 64],⟨areaIndex (1,2,7),true,(53197/500000)⟩⟩,
   .regular ⟨.polynomial 16,[103, 85, 102, 15, 7],⟨areaIndex (1,3,9),true,(6349/40000)⟩⟩, .regular ⟨.polynomial 14,[1, 103, 99],⟨areaIndex (1,2,3),true,(146197/500000)⟩⟩,
   .regular ⟨.polynomial 7,[0],⟨areaIndex (1,2,5),true,(146197/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[68, 76, 11, 101, 1, 0],⟨areaIndex (1,2,7),true,(106411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[67, 85, 95, 96, 6, 92, 91],⟨areaIndex (3,4,7),true,(120693/1000000)⟩⟩, .regular ⟨.polynomial 10,[1, 107, 103],⟨areaIndex (1,2,3),true,(292411/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[104, 100, 1],⟨areaIndex (2,3,4),true,(306693/1000000)⟩⟩, .regular ⟨.polynomial 13,[1, 15, 4, 105, 72],⟨areaIndex (1,2,7),true,(21283/200000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 110, 106],⟨areaIndex (1,2,3),true,(58483/200000)⟩⟩, .regular ⟨.polynomial 7,[0],⟨areaIndex (1,2,5),true,(58483/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(58483/200000)⟩, ⟨areaIndex (1,2,3),true,(58483/200000)⟩, ⟨areaIndex (1,2,7),true,(21283/200000)⟩,
   ⟨areaIndex (2,3,4),true,(306693/1000000)⟩, ⟨areaIndex (1,2,3),true,(292411/1000000)⟩, ⟨areaIndex (3,4,7),true,(120693/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(106411/1000000)⟩, ⟨areaIndex (1,2,5),true,(146197/500000)⟩, ⟨areaIndex (1,2,3),true,(146197/500000)⟩,
   ⟨areaIndex (1,3,9),true,(6349/40000)⟩, ⟨areaIndex (1,2,7),true,(53197/500000)⟩, ⟨areaIndex (4,5,7),true,(19337/62500)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[75, 83, 18, 108, 1, 0],⟨areaIndex (1,2,7),true,(106419/1000000)⟩⟩, .regular ⟨.polynomial 10,[0, 113, 109],⟨areaIndex (1,2,3),true,(292419/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[0, 20, 2, 110, 77],⟨areaIndex (1,2,7),true,(5321/50000)⟩⟩, .regular ⟨.polynomial 14,[0, 115, 111],⟨areaIndex (1,2,3),true,(14621/50000)⟩⟩,
   .regular ⟨.polynomial 7,[0],⟨areaIndex (1,2,5),true,(14621/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[80, 88, 23, 113, 1, 0],⟨areaIndex (1,2,7),true,(106421/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 118, 114],⟨areaIndex (1,2,3),true,(292421/1000000)⟩⟩, .regular ⟨.polynomial 17,[0, 29, 2, 10, 82],⟨areaIndex (1,2,4),true,(149549/500000)⟩⟩,
   .regular ⟨.polynomial 18,[1, 19, 121, 112, 3, 13, 83],⟨areaIndex (1,4,7),true,(126303/500000)⟩⟩, .regular ⟨.polynomial 7,[2],⟨areaIndex (1,2,5),true,(292421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[94, 104, 106, 108, 3, 2, 0],⟨areaIndex (1,2,8),true,(293997/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(293997/1000000)⟩, ⟨areaIndex (1,2,5),true,(292421/1000000)⟩, ⟨areaIndex (1,4,7),true,(126303/500000)⟩,
   ⟨areaIndex (1,2,4),true,(149549/500000)⟩, ⟨areaIndex (1,2,3),true,(292421/1000000)⟩, ⟨areaIndex (1,2,7),true,(106421/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(14621/50000)⟩, ⟨areaIndex (1,2,3),true,(14621/50000)⟩, ⟨areaIndex (1,2,7),true,(5321/50000)⟩,
   ⟨areaIndex (1,2,3),true,(292419/1000000)⟩, ⟨areaIndex (1,2,7),true,(106419/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(292421/1000000)⟩, ⟨areaIndex (1,2,7),true,(106421/1000000)⟩, ⟨areaIndex (1,2,8),true,(293997/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(6349/40000)⟩,
   ⟨areaIndex (1,4,7),true,(126303/500000)⟩, ⟨areaIndex (2,3,4),true,(306693/1000000)⟩, ⟨areaIndex (2,3,4),false,(142307/250000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,8),false,(514959/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(17593/40000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state7.contains) = true := by decide +kernel
  intro e he
  exact hb8 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpmStage0
