module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(344603/500000)), ((105659/1000000),(299233/1000000)), ((93/250),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(299233/1000000)), ((86121/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((153741/500000),(907/1000)), ((119811/1000000),(667053/1000000)), ((121787/500000),(893993/1000000)), ((120971/1000000),(907/1000)), ((557493/1000000),(1)), ((119813/1000000),(119149/157000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false,
   Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(286891177123/500000000000)⟩, ⟨areaIndex (2,4,9),false,(130330263809/157000000000)⟩, ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩,
   ⟨areaIndex (1,4,5),false,(299233/1000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(213108822877/500000000000)⟩, ⟨areaIndex (1,3,4),true,(700767/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(94218092377/500000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(105659/1000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (286891177123/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (130330263809/157000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (869571287/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (299233/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (212224997253/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (213108822877/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (700767/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (94218092377/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 4 0 3 7 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 3 8 0 1 4 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .affine (0,2,3,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def terms11 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation14 : Relation := .fan (2,3,8) 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (3,4,7) 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 5 0 2 3 4

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 3 8 0 2 4 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨3,0,4,7,9⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨3,1,4,7,9⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 1 7 2 3 4 5

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 3 8 1 2 4 5

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 7 8 1 2 3 4

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (1,3,4,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29]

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
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   clause11_holds S hs,
   clause12_holds S hs,
   clause13_holds S hs,
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 22, 19],⟨areaIndex (3,4,7),false,(170893/250000)⟩⟩, .regular ⟨.polynomial 1,[3, 19, 14],⟨areaIndex (2,3,8),false,(170893/250000)⟩⟩,
   .regular ⟨.polynomial 2,[25, 19, 24, 20, 0],⟨areaIndex (2,4,7),true,(107071/1000000)⟩⟩, .regular ⟨.polynomial 3,[29, 14, 28, 16, 3],⟨areaIndex (1,3,8),true,(22833/125000)⟩⟩,
   .regular ⟨.polynomial 4,[40, 19, 35, 30, 9],⟨areaIndex (1,4,5),true,(111497/1000000)⟩⟩, .regular ⟨.polynomial 5,[39, 20, 36, 28, 10],⟨areaIndex (2,4,5),true,(137961/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[29, 13, 3, 19, 5],⟨areaIndex (2,4,8),true,(21797/200000)⟩⟩, .regular ⟨.polynomial 7,[42, 22, 38, 32, 10],⟨areaIndex (0,3,5),true,(219177/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[18, 42, 38, 31, 40, 5, 9],⟨areaIndex (0,3,7),true,(22171/200000)⟩⟩, .regular ⟨.polynomial 9,[45, 20, 40, 5, 44, 22, 12],⟨areaIndex (0,3,8),true,(118513/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[43, 1, 32],⟨areaIndex (0,2,3),true,(59371/200000)⟩⟩, .regular ⟨.polynomial 11,[40],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(59371/200000)⟩, ⟨areaIndex (0,3,8),true,(118513/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(22171/200000)⟩, ⟨areaIndex (0,3,5),true,(219177/1000000)⟩, ⟨areaIndex (2,4,8),true,(21797/200000)⟩,
   ⟨areaIndex (2,4,5),true,(137961/1000000)⟩, ⟨areaIndex (1,4,5),true,(111497/1000000)⟩, ⟨areaIndex (1,3,8),true,(22833/125000)⟩,
   ⟨areaIndex (2,4,7),true,(107071/1000000)⟩, ⟨areaIndex (2,3,8),false,(170893/250000)⟩, ⟨areaIndex (3,4,7),false,(170893/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[27],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 13,[36],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 13,[8],⟨areaIndex (2,3,4),false,(862039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[21, 31, 45, 48, 5, 36, 24],⟨areaIndex (3,7,8),true,(121343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[1, 30, 13, 38, 1],⟨areaIndex (3,4,7),false,(41373/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[2, 30, 10, 38, 2],⟨areaIndex (2,3,8),false,(330027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[0, 2, 35, 40, 41, 11],⟨areaIndex (2,4,7),true,(56569/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[2, 26, 3, 32, 42, 0],⟨areaIndex (2,4,8),true,(56697/500000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 42, 1],⟨areaIndex (3,4,7),false,(655901/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 1, 34],⟨areaIndex (2,3,8),false,(131129/200000)⟩⟩,
   .regular ⟨.polynomial 14,[44, 39, 6],⟨areaIndex (2,3,8),true,(307343/1000000)⟩⟩, .regular ⟨.polynomial 15,[36, 7, 30],⟨areaIndex (3,4,7),true,(307343/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(307343/1000000)⟩, ⟨areaIndex (2,3,8),true,(307343/1000000)⟩, ⟨areaIndex (2,3,8),false,(131129/200000)⟩,
   ⟨areaIndex (3,4,7),false,(655901/1000000)⟩, ⟨areaIndex (2,4,8),true,(56697/500000)⟩, ⟨areaIndex (2,4,7),true,(56569/500000)⟩,
   ⟨areaIndex (2,3,8),false,(330027/500000)⟩, ⟨areaIndex (3,4,7),false,(41373/62500)⟩, ⟨areaIndex (3,7,8),true,(121343/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(862039/1000000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 16,[53, 18, 12, 47, 11],⟨areaIndex (1,2,4),true,(321937/1000000)⟩⟩, .regular ⟨.polynomial 2,[48, 42, 47, 5, 3],⟨areaIndex (2,4,7),true,(28631/250000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 41, 18, 49, 13],⟨areaIndex (0,3,4),true,(325841/1000000)⟩⟩, .regular ⟨.polynomial 18,[31, 14, 56, 42, 50],⟨areaIndex (1,3,5),false,(816973/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[64, 51, 1, 3, 32],⟨areaIndex (0,2,4),true,(199283/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 44, 60, 52, 15],⟨areaIndex (0,3,4),true,(19631/50000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 45, 25, 53, 34],⟨areaIndex (2,4,5),true,(23369/125000)⟩⟩, .regular ⟨.polynomial 20,[35, 17, 6, 46, 54],⟨areaIndex (1,4,5),false,(264911/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[55, 39, 6, 45, 11],⟨areaIndex (2,4,8),true,(1433/12500)⟩⟩, .regular ⟨.polynomial 21,[68, 2, 64, 21, 1],⟨areaIndex (0,2,5),true,(163577/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[23, 29, 57, 69, 4, 22, 6],⟨areaIndex (0,2,4),true,(63399/250000)⟩⟩, .regular ⟨.polynomial 8,[45, 0, 65, 58, 67, 9, 36],⟨areaIndex (0,3,7),true,(11899/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(11899/100000)⟩, ⟨areaIndex (0,2,4),true,(63399/250000)⟩, ⟨areaIndex (0,2,5),true,(163577/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(1433/12500)⟩, ⟨areaIndex (1,4,5),false,(264911/1000000)⟩, ⟨areaIndex (2,4,5),true,(23369/125000)⟩,
   ⟨areaIndex (0,3,4),true,(19631/50000)⟩, ⟨areaIndex (0,2,4),true,(199283/1000000)⟩, ⟨areaIndex (1,3,5),false,(816973/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(325841/1000000)⟩, ⟨areaIndex (2,4,7),true,(28631/250000)⟩, ⟨areaIndex (1,2,4),true,(321937/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 23,[1, 47, 67, 13, 2, 49, 22],⟨areaIndex (0,3,8),true,(55049/250000)⟩⟩, .regular ⟨.polynomial 10,[70, 1, 59],⟨areaIndex (0,2,3),true,(30499/100000)⟩⟩,
   .regular ⟨.polynomial 13,[7],⟨areaIndex (2,3,4),false,(101631/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[45, 55, 69, 72, 2, 16, 48],⟨areaIndex (3,7,8),true,(8673/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[1, 16, 14, 62, 1],⟨areaIndex (3,4,7),false,(151381/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[2, 54, 8, 18, 2],⟨areaIndex (2,3,8),false,(18919/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[0, 2, 59, 64, 65, 9],⟨areaIndex (2,4,7),true,(124219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[2, 50, 3, 56, 66, 0],⟨areaIndex (2,4,8),true,(62833/500000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 66, 1],⟨areaIndex (3,4,7),false,(595829/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 1, 58],⟨areaIndex (2,3,8),false,(297191/500000)⟩⟩,
   .regular ⟨.polynomial 14,[68, 63, 6],⟨areaIndex (2,3,8),true,(10149/31250)⟩⟩, .regular ⟨.polynomial 15,[60, 7, 54],⟨areaIndex (3,4,7),true,(10149/31250)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(10149/31250)⟩, ⟨areaIndex (2,3,8),true,(10149/31250)⟩, ⟨areaIndex (2,3,8),false,(297191/500000)⟩,
   ⟨areaIndex (3,4,7),false,(595829/1000000)⟩, ⟨areaIndex (2,4,8),true,(62833/500000)⟩, ⟨areaIndex (2,4,7),true,(124219/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(18919/31250)⟩, ⟨areaIndex (3,4,7),false,(151381/250000)⟩, ⟨areaIndex (3,7,8),true,(8673/62500)⟩,
   ⟨areaIndex (2,3,4),false,(101631/125000)⟩, ⟨areaIndex (0,2,3),true,(30499/100000)⟩, ⟨areaIndex (0,3,8),true,(55049/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 16,[77, 17, 36, 71, 35],⟨areaIndex (1,2,4),true,(68179/200000)⟩⟩, .regular ⟨.polynomial 2,[72, 66, 71, 5, 3],⟨areaIndex (2,4,7),true,(128249/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[15, 65, 81, 73, 36],⟨areaIndex (0,3,4),true,(442141/1000000)⟩⟩, .regular ⟨.polynomial 20,[2, 66, 46, 74, 55],⟨areaIndex (2,4,5),true,(96433/500000)⟩⟩,
   .regular ⟨.polynomial 20,[56, 38, 3, 67, 75],⟨areaIndex (1,4,5),false,(25729/100000)⟩⟩, .regular ⟨.polynomial 6,[76, 60, 3, 66, 8],⟨areaIndex (2,4,8),true,(6417/50000)⟩⟩,
   .regular ⟨.polynomial 21,[89, 2, 85, 42, 1],⟨areaIndex (0,2,5),true,(533/3125)⟩⟩, .regular ⟨.polynomial 22,[17, 50, 78, 90, 4, 43, 27],⟨areaIndex (0,2,4),true,(135809/500000)⟩⟩,
   .regular ⟨.polynomial 8,[66, 0, 86, 79, 88, 6, 57],⟨areaIndex (0,3,7),true,(61273/500000)⟩⟩, .regular ⟨.polynomial 23,[1, 68, 88, 10, 2, 70, 43],⟨areaIndex (0,3,8),true,(233091/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[91, 1, 80],⟨areaIndex (0,2,3),true,(154273/500000)⟩⟩, .regular ⟨.polynomial 13,[7],⟨areaIndex (2,3,4),false,(403567/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(403567/500000)⟩, ⟨areaIndex (0,2,3),true,(154273/500000)⟩, ⟨areaIndex (0,3,8),true,(233091/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(61273/500000)⟩, ⟨areaIndex (0,2,4),true,(135809/500000)⟩, ⟨areaIndex (0,2,5),true,(533/3125)⟩,
   ⟨areaIndex (2,4,8),true,(6417/50000)⟩, ⟨areaIndex (1,4,5),false,(25729/100000)⟩, ⟨areaIndex (2,4,5),true,(96433/500000)⟩,
   ⟨areaIndex (0,3,4),true,(442141/1000000)⟩, ⟨areaIndex (2,4,7),true,(128249/1000000)⟩, ⟨areaIndex (1,2,4),true,(68179/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[66, 76, 90, 93, 2, 13, 69],⟨areaIndex (3,7,8),true,(142831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[1, 13, 11, 83, 1],⟨areaIndex (3,4,7),false,(117177/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[2, 75, 8, 15, 50, 87, 57],⟨areaIndex (1,5,8),true,(180839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[3, 76, 9, 16, 3],⟨areaIndex (2,3,8),false,(292897/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[0, 3, 81, 86, 52, 89, 1],⟨areaIndex (1,5,7),true,(243729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[1, 4, 82, 87, 88, 11],⟨areaIndex (2,4,7),true,(130553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[4, 73, 5, 79, 91, 61, 1],⟨areaIndex (1,5,8),true,(182443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[5, 74, 6, 80, 90, 1],⟨areaIndex (2,4,8),true,(32721/250000)⟩⟩,
   .regular ⟨.polynomial 0,[8, 90, 2],⟨areaIndex (3,4,7),false,(583581/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 1, 82],⟨areaIndex (2,3,8),false,(2333/4000)⟩⟩,
   .regular ⟨.polynomial 14,[92, 87, 9],⟨areaIndex (2,3,8),true,(328831/1000000)⟩⟩, .regular ⟨.polynomial 15,[84, 10, 78],⟨areaIndex (3,4,7),true,(328831/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(328831/1000000)⟩, ⟨areaIndex (2,3,8),true,(328831/1000000)⟩, ⟨areaIndex (2,3,8),false,(2333/4000)⟩,
   ⟨areaIndex (3,4,7),false,(583581/1000000)⟩, ⟨areaIndex (2,4,8),true,(32721/250000)⟩, ⟨areaIndex (1,5,8),true,(182443/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(130553/1000000)⟩, ⟨areaIndex (1,5,7),true,(243729/1000000)⟩, ⟨areaIndex (2,3,8),false,(292897/500000)⟩,
   ⟨areaIndex (1,5,8),true,(180839/1000000)⟩, ⟨areaIndex (3,4,7),false,(117177/200000)⟩, ⟨areaIndex (3,7,8),true,(142831/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 16,[101, 20, 60, 95, 59],⟨areaIndex (1,2,4),true,(343183/1000000)⟩⟩, .regular ⟨.polynomial 2,[96, 90, 95, 5, 3],⟨areaIndex (2,4,7),true,(16441/125000)⟩⟩,
   .regular ⟨.polynomial 5,[18, 89, 105, 97, 60],⟨areaIndex (0,3,4),true,(458573/1000000)⟩⟩, .regular ⟨.polynomial 20,[2, 90, 70, 98, 79],⟨areaIndex (2,4,5),true,(9679/50000)⟩⟩,
   .regular ⟨.polynomial 20,[80, 62, 3, 91, 99],⟨areaIndex (1,4,5),false,(25637/100000)⟩⟩, .regular ⟨.polynomial 6,[100, 84, 3, 90, 8],⟨areaIndex (2,4,8),true,(32889/250000)⟩⟩,
   .regular ⟨.polynomial 21,[113, 2, 109, 66, 1],⟨areaIndex (0,2,5),true,(171431/1000000)⟩⟩, .regular ⟨.polynomial 22,[20, 74, 102, 114, 4, 67, 51],⟨areaIndex (0,2,4),true,(55543/200000)⟩⟩,
   .regular ⟨.polynomial 8,[90, 0, 110, 103, 112, 6, 81],⟨areaIndex (0,3,7),true,(123597/1000000)⟩⟩, .regular ⟨.polynomial 23,[1, 92, 112, 10, 2, 94, 67],⟨areaIndex (0,3,8),true,(236443/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[115, 1, 104],⟨areaIndex (0,2,3),true,(309597/1000000)⟩⟩, .regular ⟨.polynomial 13,[7],⟨areaIndex (2,3,4),false,(40321/50000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(40321/50000)⟩, ⟨areaIndex (0,2,3),true,(309597/1000000)⟩, ⟨areaIndex (0,3,8),true,(236443/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(123597/1000000)⟩, ⟨areaIndex (0,2,4),true,(55543/200000)⟩, ⟨areaIndex (0,2,5),true,(171431/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(32889/250000)⟩, ⟨areaIndex (1,4,5),false,(25637/100000)⟩, ⟨areaIndex (2,4,5),true,(9679/50000)⟩,
   ⟨areaIndex (0,3,4),true,(458573/1000000)⟩, ⟨areaIndex (2,4,7),true,(16441/125000)⟩, ⟨areaIndex (1,2,4),true,(343183/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[90, 100, 114, 117, 2, 13, 93],⟨areaIndex (3,7,8),true,(8989/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[1, 13, 11, 107, 1],⟨areaIndex (3,4,7),false,(145473/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[2, 99, 8, 15, 2],⟨areaIndex (2,3,8),false,(72733/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[0, 2, 104, 109, 75, 112, 20],⟨areaIndex (1,5,7),true,(30659/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[1, 3, 105, 110, 111, 10],⟨areaIndex (2,4,7),true,(131949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[3, 96, 4, 102, 114, 84, 1],⟨areaIndex (1,5,8),true,(183177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[4, 97, 5, 103, 113, 1],⟨areaIndex (2,4,8),true,(66003/500000)⟩⟩, .regular ⟨.polynomial 0,[7, 113, 2],⟨areaIndex (3,4,7),false,(581471/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[8, 1, 105],⟨areaIndex (2,3,8),false,(290707/500000)⟩⟩, .regular ⟨.polynomial 14,[115, 110, 8],⟨areaIndex (2,3,8),true,(10307/31250)⟩⟩,
   .regular ⟨.polynomial 15,[107, 9, 101],⟨areaIndex (3,4,7),true,(10307/31250)⟩⟩, .regular ⟨.polynomial 16,[124, 19, 83, 118, 82],⟨areaIndex (1,2,4),true,(17173/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(17173/50000)⟩, ⟨areaIndex (3,4,7),true,(10307/31250)⟩, ⟨areaIndex (2,3,8),true,(10307/31250)⟩,
   ⟨areaIndex (2,3,8),false,(290707/500000)⟩, ⟨areaIndex (3,4,7),false,(581471/1000000)⟩, ⟨areaIndex (2,4,8),true,(66003/500000)⟩,
   ⟨areaIndex (1,5,8),true,(183177/1000000)⟩, ⟨areaIndex (2,4,7),true,(131949/1000000)⟩, ⟨areaIndex (1,5,7),true,(30659/125000)⟩,
   ⟨areaIndex (2,3,8),false,(72733/125000)⟩, ⟨areaIndex (3,4,7),false,(145473/250000)⟩, ⟨areaIndex (3,7,8),true,(8989/62500)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 2,[119, 113, 118, 5, 3],⟨areaIndex (2,4,7),true,(132123/1000000)⟩⟩, .regular ⟨.polynomial 24,[22, 107, 16, 109, 5],⟨areaIndex (0,3,9),true,(93111/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[18, 113, 129, 121, 84],⟨areaIndex (0,3,4),true,(116033/250000)⟩⟩, .regular ⟨.polynomial 20,[3, 114, 94, 122, 103],⟨areaIndex (2,4,5),true,(96833/500000)⟩⟩,
   .regular ⟨.polynomial 20,[104, 86, 4, 115, 123],⟨areaIndex (1,4,5),false,(128129/500000)⟩⟩, .regular ⟨.polynomial 6,[124, 108, 4, 114, 9],⟨areaIndex (2,4,8),true,(132129/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[137, 2, 133, 90, 1],⟨areaIndex (0,2,5),true,(171537/1000000)⟩⟩, .regular ⟨.polynomial 22,[20, 98, 126, 138, 4, 91, 75],⟨areaIndex (0,2,4),true,(279757/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[114, 0, 134, 127, 6, 7, 105],⟨areaIndex (0,3,7),true,(12391/100000)⟩⟩, .regular ⟨.polynomial 23,[1, 116, 136, 11, 2, 118, 91],⟨areaIndex (0,3,8),true,(118699/500000)⟩⟩,
   .regular ⟨.polynomial 10,[139, 1, 128],⟨areaIndex (0,2,3),true,(30991/100000)⟩⟩, .regular ⟨.polynomial 13,[7],⟨areaIndex (2,3,4),false,(403167/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(403167/500000)⟩, ⟨areaIndex (0,2,3),true,(30991/100000)⟩, ⟨areaIndex (0,3,8),true,(118699/500000)⟩,
   ⟨areaIndex (0,3,7),true,(12391/100000)⟩, ⟨areaIndex (0,2,4),true,(279757/1000000)⟩, ⟨areaIndex (0,2,5),true,(171537/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(132129/1000000)⟩, ⟨areaIndex (1,4,5),false,(128129/500000)⟩, ⟨areaIndex (2,4,5),true,(96833/500000)⟩,
   ⟨areaIndex (0,3,4),true,(116033/250000)⟩, ⟨areaIndex (0,3,9),true,(93111/1000000)⟩, ⟨areaIndex (2,4,7),true,(132123/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[114, 124, 138, 141, 2, 14, 117],⟨areaIndex (3,7,8),true,(28817/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[1, 14, 12, 131, 1],⟨areaIndex (3,4,7),false,(581211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[2, 123, 8, 16, 2],⟨areaIndex (2,3,8),false,(116241/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[0, 2, 128, 133, 99, 136, 21],⟨areaIndex (1,5,7),true,(245821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[1, 3, 129, 134, 135, 10],⟨areaIndex (2,4,7),true,(13219/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[3, 120, 4, 126, 138, 108, 1],⟨areaIndex (1,5,8),true,(45837/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[4, 121, 5, 127, 137, 1],⟨areaIndex (2,4,8),true,(132199/1000000)⟩⟩, .regular ⟨.polynomial 0,[7, 137, 2],⟨areaIndex (3,4,7),false,(72643/125000)⟩⟩,
   .regular ⟨.polynomial 1,[8, 1, 129],⟨areaIndex (2,3,8),false,(116227/200000)⟩⟩, .regular ⟨.polynomial 14,[139, 134, 8],⟨areaIndex (2,3,8),true,(66017/200000)⟩⟩,
   .regular ⟨.polynomial 15,[131, 9, 125],⟨areaIndex (3,4,7),true,(66017/200000)⟩⟩, .regular ⟨.polynomial 16,[148, 19, 107, 142, 106],⟨areaIndex (1,2,4),true,(343493/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(343493/1000000)⟩, ⟨areaIndex (3,4,7),true,(66017/200000)⟩, ⟨areaIndex (2,3,8),true,(66017/200000)⟩,
   ⟨areaIndex (2,3,8),false,(116227/200000)⟩, ⟨areaIndex (3,4,7),false,(72643/125000)⟩, ⟨areaIndex (2,4,8),true,(132199/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(45837/250000)⟩, ⟨areaIndex (2,4,7),true,(13219/100000)⟩, ⟨areaIndex (1,5,7),true,(245821/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(116241/200000)⟩, ⟨areaIndex (3,4,7),false,(581211/1000000)⟩, ⟨areaIndex (3,7,8),true,(28817/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 2,[143, 137, 142, 5, 3],⟨areaIndex (2,4,7),true,(132217/1000000)⟩⟩, .regular ⟨.polynomial 24,[22, 131, 16, 133, 5],⟨areaIndex (0,3,9),true,(94103/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[18, 137, 153, 145, 108],⟨areaIndex (0,3,4),true,(232997/500000)⟩⟩, .regular ⟨.polynomial 20,[3, 138, 118, 146, 127],⟨areaIndex (2,4,5),true,(193677/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[128, 110, 4, 139, 147],⟨areaIndex (1,4,5),false,(51249/200000)⟩⟩, .regular ⟨.polynomial 6,[148, 132, 4, 138, 9],⟨areaIndex (2,4,8),true,(66109/500000)⟩⟩,
   .regular ⟨.polynomial 21,[161, 2, 157, 114, 1],⟨areaIndex (0,2,5),true,(3431/20000)⟩⟩, .regular ⟨.polynomial 22,[20, 122, 150, 162, 4, 115, 99],⟨areaIndex (0,2,4),true,(56087/200000)⟩⟩,
   .regular ⟨.polynomial 8,[138, 0, 158, 151, 6, 7, 129],⟨areaIndex (0,3,7),true,(62077/500000)⟩⟩, .regular ⟨.polynomial 23,[1, 140, 160, 11, 2, 142, 115],⟨areaIndex (0,3,8),true,(237687/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[163, 1, 152],⟨areaIndex (0,2,3),true,(155077/500000)⟩⟩, .regular ⟨.polynomial 13,[7],⟨areaIndex (2,3,4),false,(806323/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(806323/1000000)⟩, ⟨areaIndex (0,2,3),true,(155077/500000)⟩, ⟨areaIndex (0,3,8),true,(237687/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(62077/500000)⟩, ⟨areaIndex (0,2,4),true,(56087/200000)⟩, ⟨areaIndex (0,2,5),true,(3431/20000)⟩,
   ⟨areaIndex (2,4,8),true,(66109/500000)⟩, ⟨areaIndex (1,4,5),false,(51249/200000)⟩, ⟨areaIndex (2,4,5),true,(193677/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(232997/500000)⟩, ⟨areaIndex (0,3,9),true,(94103/1000000)⟩, ⟨areaIndex (2,4,7),true,(132217/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[138, 148, 162, 165, 2, 14, 141],⟨areaIndex (3,7,8),true,(144159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[1, 14, 12, 155, 1],⟨areaIndex (3,4,7),false,(290553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[2, 147, 8, 16, 2],⟨areaIndex (2,3,8),false,(116221/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[0, 2, 152, 157, 123, 160, 21],⟨areaIndex (1,5,7),true,(49189/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[1, 3, 153, 158, 159, 10],⟨areaIndex (2,4,7),true,(132227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[3, 144, 4, 150, 162, 132, 1],⟨areaIndex (1,5,8),true,(183381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[4, 145, 5, 151, 161, 1],⟨areaIndex (2,4,8),true,(132229/1000000)⟩⟩, .regular ⟨.polynomial 0,[7, 161, 2],⟨areaIndex (3,4,7),false,(72637/125000)⟩⟩,
   .regular ⟨.polynomial 1,[8, 1, 153],⟨areaIndex (2,3,8),false,(290547/500000)⟩⟩, .regular ⟨.polynomial 14,[163, 158, 8],⟨areaIndex (2,3,8),true,(330159/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[155, 9, 149],⟨areaIndex (3,4,7),true,(330159/1000000)⟩⟩, .regular ⟨.polynomial 16,[172, 19, 131, 166, 130],⟨areaIndex (1,2,4),true,(343497/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(343497/1000000)⟩, ⟨areaIndex (3,4,7),true,(330159/1000000)⟩, ⟨areaIndex (2,3,8),true,(330159/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(290547/500000)⟩, ⟨areaIndex (3,4,7),false,(72637/125000)⟩, ⟨areaIndex (2,4,8),true,(132229/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(183381/1000000)⟩, ⟨areaIndex (2,4,7),true,(132227/1000000)⟩, ⟨areaIndex (1,5,7),true,(49189/200000)⟩,
   ⟨areaIndex (2,3,8),false,(116221/200000)⟩, ⟨areaIndex (3,4,7),false,(290553/500000)⟩, ⟨areaIndex (3,7,8),true,(144159/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 2,[167, 161, 166, 5, 3],⟨areaIndex (2,4,7),true,(16529/125000)⟩⟩, .regular ⟨.polynomial 24,[22, 155, 16, 157, 5],⟨areaIndex (0,3,9),true,(5903/62500)⟩⟩,
   .regular ⟨.polynomial 5,[18, 161, 177, 169, 132],⟨areaIndex (0,3,4),true,(116653/250000)⟩⟩, .regular ⟨.polynomial 20,[3, 162, 142, 170, 151],⟨areaIndex (2,4,5),true,(96839/500000)⟩⟩,
   .regular ⟨.polynomial 20,[152, 134, 143, 171, 4],⟨areaIndex (3,4,5),false,(114289/200000)⟩⟩, .regular ⟨.polynomial 20,[153, 135, 5, 164, 172],⟨areaIndex (1,4,5),false,(64061/250000)⟩⟩,
   .regular ⟨.polynomial 6,[173, 157, 5, 163, 10],⟨areaIndex (2,4,8),true,(16529/125000)⟩⟩, .regular ⟨.polynomial 21,[186, 3, 182, 139, 1],⟨areaIndex (0,2,5),true,(171551/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[21, 147, 175, 187, 5, 140, 124],⟨areaIndex (0,2,4),true,(7017/25000)⟩⟩, .regular ⟨.polynomial 8,[163, 0, 183, 176, 7, 8, 154],⟨areaIndex (0,3,7),true,(62119/500000)⟩⟩,
   .regular ⟨.polynomial 23,[1, 165, 185, 12, 2, 167, 140],⟨areaIndex (0,3,8),true,(47557/200000)⟩⟩, .regular ⟨.polynomial 10,[188, 1, 177],⟨areaIndex (0,2,3),true,(155119/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(155119/500000)⟩, ⟨areaIndex (0,3,8),true,(47557/200000)⟩, ⟨areaIndex (0,3,7),true,(62119/500000)⟩,
   ⟨areaIndex (0,2,4),true,(7017/25000)⟩, ⟨areaIndex (0,2,5),true,(171551/1000000)⟩, ⟨areaIndex (2,4,8),true,(16529/125000)⟩,
   ⟨areaIndex (1,4,5),false,(64061/250000)⟩, ⟨areaIndex (3,4,5),false,(114289/200000)⟩, ⟨areaIndex (2,4,5),true,(96839/500000)⟩,
   ⟨areaIndex (0,3,4),true,(116653/250000)⟩, ⟨areaIndex (0,3,9),true,(5903/62500)⟩, ⟨areaIndex (2,4,7),true,(16529/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 13,[8],⟨areaIndex (2,3,4),false,(403161/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[163, 173, 187, 190, 2, 15, 166],⟨areaIndex (3,7,8),true,(72091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[1, 15, 13, 180, 1],⟨areaIndex (3,4,7),false,(58109/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[2, 172, 8, 17, 2],⟨areaIndex (2,3,8),false,(58109/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[0, 2, 177, 182, 148, 185, 22],⟨areaIndex (1,5,7),true,(24597/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[1, 3, 178, 183, 184, 10],⟨areaIndex (2,4,7),true,(132233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[13, 170, 173, 175, 191, 18, 150],⟨areaIndex (1,2,8),true,(36187/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[4, 170, 5, 176, 188, 158, 2],⟨areaIndex (1,5,8),true,(183387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[5, 171, 6, 177, 187, 2],⟨areaIndex (2,4,8),true,(132233/1000000)⟩⟩, .regular ⟨.polynomial 0,[8, 187, 3],⟨areaIndex (3,4,7),false,(581089/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[9, 1, 179],⟨areaIndex (2,3,8),false,(581089/1000000)⟩⟩, .regular ⟨.polynomial 14,[189, 184, 9],⟨areaIndex (2,3,8),true,(165091/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(165091/500000)⟩, ⟨areaIndex (2,3,8),false,(581089/1000000)⟩, ⟨areaIndex (3,4,7),false,(581089/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(132233/1000000)⟩, ⟨areaIndex (1,5,8),true,(183387/1000000)⟩, ⟨areaIndex (1,2,8),true,(36187/125000)⟩,
   ⟨areaIndex (2,4,7),true,(132233/1000000)⟩, ⟨areaIndex (1,5,7),true,(24597/100000)⟩, ⟨areaIndex (2,3,8),false,(58109/100000)⟩,
   ⟨areaIndex (3,4,7),false,(58109/100000)⟩, ⟨areaIndex (3,7,8),true,(72091/500000)⟩, ⟨areaIndex (2,3,4),false,(403161/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 16,[197, 20, 156, 191, 155],⟨areaIndex (1,2,4),true,(171749/500000)⟩⟩, .regular ⟨.polynomial 24,[22, 179, 15, 181, 3],⟨areaIndex (0,3,9),true,(47281/500000)⟩⟩,
   .regular ⟨.polynomial 25,[196, 180, 194, 182, 4],⟨areaIndex (1,3,9),true,(127037/1000000)⟩⟩, .regular ⟨.polynomial 5,[18, 186, 202, 194, 157],⟨areaIndex (0,3,4),true,(93367/200000)⟩⟩,
   .regular ⟨.polynomial 20,[176, 158, 3, 187, 195],⟨areaIndex (1,4,5),false,(256243/1000000)⟩⟩, .regular ⟨.polynomial 21,[208, 25, 204, 161, 0],⟨areaIndex (0,2,5),true,(5361/31250)⟩⟩,
   .regular ⟨.polynomial 22,[18, 169, 197, 209, 2, 162, 146],⟨areaIndex (0,2,4),true,(280767/1000000)⟩⟩, .regular ⟨.polynomial 8,[185, 0, 205, 198, 5, 13, 176],⟨areaIndex (0,3,7),true,(62133/500000)⟩⟩,
   .regular ⟨.polynomial 23,[1, 187, 207, 8, 2, 189, 162],⟨areaIndex (0,3,8),true,(118909/500000)⟩⟩, .regular ⟨.polynomial 10,[210, 1, 199],⟨areaIndex (0,2,3),true,(155133/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[184, 194, 208, 211, 1, 10, 187],⟨areaIndex (3,7,8),true,(14419/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[12, 0, 196, 201, 167, 204, 15],⟨areaIndex (1,5,7),true,(9839/40000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(9839/40000)⟩, ⟨areaIndex (3,7,8),true,(14419/100000)⟩, ⟨areaIndex (0,2,3),true,(155133/500000)⟩,
   ⟨areaIndex (0,3,8),true,(118909/500000)⟩, ⟨areaIndex (0,3,7),true,(62133/500000)⟩, ⟨areaIndex (0,2,4),true,(280767/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(5361/31250)⟩, ⟨areaIndex (1,4,5),false,(256243/1000000)⟩, ⟨areaIndex (0,3,4),true,(93367/200000)⟩,
   ⟨areaIndex (1,3,9),true,(127037/1000000)⟩, ⟨areaIndex (0,3,9),true,(47281/500000)⟩, ⟨areaIndex (1,2,4),true,(171749/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,3,5, true⟩,[13, 1, 197, 202, 167, 191],⟨areaIndex (3,5,7),false,(118833/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[15, 188, 2, 194, 206, 176, 1],⟨areaIndex (1,5,8),true,(45847/250000)⟩⟩,
   .regular ⟨.polynomial 14,[204, 199, 3],⟨areaIndex (2,3,8),true,(33019/100000)⟩⟩, .regular ⟨.polynomial 24,[11, 193, 7, 195, 17],⟨areaIndex (0,3,9),true,(47301/500000)⟩⟩,
   .regular ⟨.polynomial 5,[9, 199, 215, 207, 170],⟨areaIndex (0,3,4),true,(93383/200000)⟩⟩, .regular ⟨.polynomial 22,[7, 180, 208, 220, 0, 173, 157],⟨areaIndex (0,2,4),true,(140399/500000)⟩⟩,
   .regular ⟨.polynomial 8,[196, 0, 216, 209, 2, 24, 187],⟨areaIndex (0,3,7),true,(31069/250000)⟩⟩, .regular ⟨.polynomial 23,[1, 198, 218, 4, 13, 200, 173],⟨areaIndex (0,3,8),true,(23783/100000)⟩⟩,
   .regular ⟨.polynomial 10,[221, 1, 210],⟨areaIndex (0,2,3),true,(77569/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[195, 205, 219, 222, 1, 6, 198],⟨areaIndex (3,7,8),true,(2253/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[23, 0, 207, 212, 178, 215, 8],⟨areaIndex (1,5,7),true,(30747/125000)⟩⟩, .regular ⟨.polynomial 14,[213, 208, 1],⟨areaIndex (2,3,8),true,(20637/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(20637/62500)⟩, ⟨areaIndex (1,5,7),true,(30747/125000)⟩, ⟨areaIndex (3,7,8),true,(2253/15625)⟩,
   ⟨areaIndex (0,2,3),true,(77569/250000)⟩, ⟨areaIndex (0,3,8),true,(23783/100000)⟩, ⟨areaIndex (0,3,7),true,(31069/250000)⟩,
   ⟨areaIndex (0,2,4),true,(140399/500000)⟩, ⟨areaIndex (0,3,4),true,(93383/200000)⟩, ⟨areaIndex (0,3,9),true,(47301/500000)⟩,
   ⟨areaIndex (2,3,8),true,(33019/100000)⟩, ⟨areaIndex (1,5,8),true,(45847/250000)⟩, ⟨areaIndex (3,5,7),false,(118833/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 15,[205, 2, 199],⟨areaIndex (3,4,7),true,(20637/62500)⟩⟩, .regular ⟨.polynomial 5,[7, 208, 224, 216, 179],⟨areaIndex (0,3,4),true,(466943/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 189, 217, 229, 0, 182, 166],⟨areaIndex (0,2,4),true,(280809/1000000)⟩⟩, .regular ⟨.polynomial 26,[218, 4, 210, 223, 47, 219, 182],⟨areaIndex (1,4,7),true,(148867/500000)⟩⟩,
   .regular ⟨.polynomial 23,[1, 207, 227, 4, 22, 209, 182],⟨areaIndex (0,3,8),true,(118917/500000)⟩⟩, .regular ⟨.polynomial 27,[28, 208, 192, 5, 185, 210, 183],⟨areaIndex (1,3,8),true,(154751/500000)⟩⟩,
   .regular ⟨.polynomial 28,[227, 205, 224, 215, 29, 8, 41],⟨areaIndex (1,7,8),true,(174431/1000000)⟩⟩, .regular ⟨.polynomial 29,[203, 1, 212],⟨areaIndex (1,4,8),false,(491839/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(491839/1000000)⟩, ⟨areaIndex (1,7,8),true,(174431/1000000)⟩, ⟨areaIndex (1,3,8),true,(154751/500000)⟩,
   ⟨areaIndex (0,3,8),true,(118917/500000)⟩, ⟨areaIndex (1,4,7),true,(148867/500000)⟩, ⟨areaIndex (0,2,4),true,(280809/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(466943/1000000)⟩, ⟨areaIndex (3,4,7),true,(20637/62500)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(466943/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(118917/500000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (1,2,4),true,(171749/500000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(36187/125000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),false,(816973/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(127037/1000000)⟩, ⟨areaIndex (1,4,7),true,(148867/500000)⟩, ⟨areaIndex (1,4,8),false,(491839/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(174431/1000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(20637/62500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(132233/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(132233/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(20637/62500)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(118833/250000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state16.contains) = true := by decide +kernel
  intro e he
  exact hb17 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmmpStage0
