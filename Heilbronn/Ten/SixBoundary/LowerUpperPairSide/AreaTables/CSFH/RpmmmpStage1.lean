module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rpmmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(29097/100000)), ((21139/200000),(561957/1000000)), ((85063/200000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(311241/500000)), ((426407/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((170127/500000),(907/1000)), ((313539/1000000),(875357/1000000)), ((144621/1000000),(10523/15625)), ((222327/500000),(907/1000)), ((788513/1000000),(1)), ((119863/1000000),(745173/1000000))]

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
   Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (0,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (0,3,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(43229017/50000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,1,4),false,(2318271837/4000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,4),true,(1661575843/5000000000)⟩, ⟨areaIndex (0,2,3),true,(24579962213/100000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (43229017/50000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (2318271837/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (1661575843/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (24579962213/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,3,4,7,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 3 4 7 8 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 8 9 0 3 4 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,3,4,7)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,3,5,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,7,8,9)

def clause11 : Clause := [(relation11.index facts false).getD []]

def terms12 : SignedPoly := [((-1),[(0,4,7),(0,1,4)]), ((1023/1000),[(0,4,7)]), ((-1023/1000),[(1,4,7)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation14 : Relation := .fan (0,3,5) 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (0,8,9) 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 7 8 0 3 4 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,3,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def terms19 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .six 0 3 2 4 5 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 4 2 5 7 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (2,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,3,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   clause12_holds S hs,
   clause13_holds S hs,
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 29, 16],⟨areaIndex (0,4,7),false,(662841/1000000)⟩⟩, .regular ⟨.polynomial 0,[4, 30, 27],⟨areaIndex (3,4,7),false,(476841/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 27, 17],⟨areaIndex (0,3,8),false,(662841/1000000)⟩⟩, .regular ⟨.polynomial 2,[5, 28, 10],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[33, 28, 32, 30, 7],⟨areaIndex (0,7,9),true,(106603/1000000)⟩⟩, .regular ⟨.polynomial 4,[37, 19, 35, 26, 5],⟨areaIndex (0,3,9),true,(101091/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[31, 14, 30, 15, 5],⟨areaIndex (4,8,9),true,(5521/50000)⟩⟩, .regular ⟨.polynomial 6,[36, 18, 33, 20, 5],⟨areaIndex (0,5,7),true,(27207/250000)⟩⟩,
   .regular ⟨.polynomial 7,[17, 2, 13, 38, 1, 37, 5],⟨areaIndex (4,7,9),true,(127047/1000000)⟩⟩, .regular ⟨.polynomial 8,[39, 14, 35, 21, 38, 2, 5],⟨areaIndex (3,4,7),true,(29031/200000)⟩⟩,
   .regular ⟨.polynomial 9,[13, 39, 0],⟨areaIndex (0,4,7),false,(305343/500000)⟩⟩, .regular ⟨.polynomial 10,[40, 3, 24],⟨areaIndex (0,3,5),true,(73707/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(73707/250000)⟩, ⟨areaIndex (0,4,7),false,(305343/500000)⟩, ⟨areaIndex (3,4,7),true,(29031/200000)⟩,
   ⟨areaIndex (4,7,9),true,(127047/1000000)⟩, ⟨areaIndex (0,5,7),true,(27207/250000)⟩, ⟨areaIndex (4,8,9),true,(5521/50000)⟩,
   ⟨areaIndex (0,3,9),true,(101091/1000000)⟩, ⟨areaIndex (0,7,9),true,(106603/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(662841/1000000)⟩, ⟨areaIndex (3,4,7),false,(476841/1000000)⟩, ⟨areaIndex (0,4,7),false,(662841/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[35, 7, 17],⟨areaIndex (0,8,9),true,(292603/1000000)⟩⟩, .support 12 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [39, 17] ⟨areaIndex (1,4,7),true,(15117/125000)⟩,
   .regular ⟨.polynomial 13,[34],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[18, 5, 41, 44, 9, 39],⟨areaIndex (0,7,9),true,(54631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,4, false⟩,[5, 25, 39, 41, 46, 6],⟨areaIndex (3,4,8),true,(127793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[6, 26, 40, 42, 41, 8],⟨areaIndex (4,8,9),true,(25007/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,3, true⟩,[20, 0, 5, 43, 21, 12],⟨areaIndex (0,3,8),false,(627877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[21, 1, 6, 44, 21],⟨areaIndex (0,8,9),false,(331051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[0, 25, 4, 43, 50, 3, 34],⟨areaIndex (3,4,7),true,(183159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[22, 0, 7, 43, 54, 9, 48],⟨areaIndex (0,5,7),true,(120293/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[25, 51, 1],⟨areaIndex (0,4,7),false,(286341/500000)⟩⟩, .regular ⟨.polynomial 14,[52, 1, 36],⟨areaIndex (0,3,5),true,(306293/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(306293/1000000)⟩, ⟨areaIndex (0,4,7),false,(286341/500000)⟩, ⟨areaIndex (0,5,7),true,(120293/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(183159/1000000)⟩, ⟨areaIndex (0,8,9),false,(331051/500000)⟩, ⟨areaIndex (0,3,8),false,(627877/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(25007/200000)⟩, ⟨areaIndex (3,4,8),true,(127793/1000000)⟩, ⟨areaIndex (0,7,9),true,(54631/500000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (1,4,7),true,(15117/125000)⟩, ⟨areaIndex (0,8,9),true,(292603/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 15,[47, 8, 29],⟨areaIndex (0,8,9),true,(147631/500000)⟩⟩, .regular ⟨.polynomial 4,[57, 39, 55, 46, 10],⟨areaIndex (0,3,9),true,(60611/500000)⟩⟩,
   .regular ⟨.polynomial 16,[56, 35, 51, 5, 3],⟨areaIndex (3,4,8),true,(28489/200000)⟩⟩, .regular ⟨.polynomial 5,[52, 18, 51, 36, 4],⟨areaIndex (4,8,9),true,(33333/250000)⟩⟩,
   .regular ⟨.polynomial 7,[37, 2, 33, 58, 0, 57, 9],⟨areaIndex (4,7,9),true,(70249/500000)⟩⟩, .regular ⟨.polynomial 17,[59, 34, 43, 52, 3, 38, 31],⟨areaIndex (3,7,8),true,(95967/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[33, 55, 3],⟨areaIndex (0,3,8),false,(153349/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[34, 10, 57, 60, 5, 55],⟨areaIndex (0,7,9),true,(115879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[9, 41, 55, 57, 56, 3],⟨areaIndex (4,8,9),true,(135517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[35, 0, 8, 58, 35],⟨areaIndex (0,8,9),false,(32581/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[0, 39, 2, 57, 64, 7, 48],⟨areaIndex (3,4,7),true,(11723/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[36, 0, 21, 57, 68, 11, 62],⟨areaIndex (0,5,7),true,(121843/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(121843/1000000)⟩, ⟨areaIndex (3,4,7),true,(11723/62500)⟩, ⟨areaIndex (0,8,9),false,(32581/50000)⟩,
   ⟨areaIndex (4,8,9),true,(135517/1000000)⟩, ⟨areaIndex (0,7,9),true,(115879/1000000)⟩, ⟨areaIndex (0,3,8),false,(153349/250000)⟩,
   ⟨areaIndex (3,7,8),true,(95967/1000000)⟩, ⟨areaIndex (4,7,9),true,(70249/500000)⟩, ⟨areaIndex (4,8,9),true,(33333/250000)⟩,
   ⟨areaIndex (3,4,8),true,(28489/200000)⟩, ⟨areaIndex (0,3,9),true,(60611/500000)⟩, ⟨areaIndex (0,8,9),true,(147631/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 19,[6, 45],⟨areaIndex (0,3,4),true,(695817/1000000)⟩⟩, .regular ⟨.polynomial 0,[40, 66, 2],⟨areaIndex (0,4,7),false,(568273/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[67, 2, 51],⟨areaIndex (0,3,5),true,(307843/1000000)⟩⟩, .regular ⟨.polynomial 15,[62, 7, 44],⟨areaIndex (0,8,9),true,(301879/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[72, 54, 3, 61, 25],⟨areaIndex (0,3,9),true,(7591/62500)⟩⟩, .regular ⟨.polynomial 16,[4, 50, 66, 6, 3],⟨areaIndex (3,4,8),true,(144569/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[67, 13, 66, 51, 4],⟨areaIndex (4,8,9),true,(17071/125000)⟩⟩, .regular ⟨.polynomial 20,[63, 72, 54, 75, 62, 4, 46],⟨areaIndex (2,5,7),true,(29017/200000)⟩⟩,
   .regular ⟨.polynomial 7,[53, 3, 49, 7, 1, 73, 13],⟨areaIndex (4,7,9),true,(18077/125000)⟩⟩, .regular ⟨.polynomial 21,[1, 70, 51, 76, 62, 72, 7],⟨areaIndex (2,5,8),true,(23337/250000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 51, 60, 69, 5, 55, 48],⟨areaIndex (3,7,8),true,(12023/125000)⟩⟩, .regular ⟨.polynomial 18,[50, 72, 5],⟨areaIndex (0,3,8),false,(76409/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(76409/125000)⟩, ⟨areaIndex (3,7,8),true,(12023/125000)⟩, ⟨areaIndex (2,5,8),true,(23337/250000)⟩,
   ⟨areaIndex (4,7,9),true,(18077/125000)⟩, ⟨areaIndex (2,5,7),true,(29017/200000)⟩, ⟨areaIndex (4,8,9),true,(17071/125000)⟩,
   ⟨areaIndex (3,4,8),true,(144569/1000000)⟩, ⟨areaIndex (0,3,9),true,(7591/62500)⟩, ⟨areaIndex (0,8,9),true,(301879/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(307843/1000000)⟩, ⟨areaIndex (0,4,7),false,(568273/1000000)⟩, ⟨areaIndex (0,3,4),true,(695817/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 22,[66, 2, 58],⟨areaIndex (2,4,5),true,(69837/250000)⟩⟩, .regular ⟨.polynomial 13,[0],⟨areaIndex (2,3,4),false,(180163/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[53, 15, 76, 79, 9, 74],⟨areaIndex (0,7,9),true,(28989/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[13, 60, 74, 76, 75, 6],⟨areaIndex (4,8,9),true,(68621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[54, 0, 12, 77, 54],⟨areaIndex (0,8,9),false,(129979/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[0, 58, 2, 76, 16, 11, 67],⟨areaIndex (3,4,7),true,(11779/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[55, 0, 40, 76, 87, 15, 81],⟨areaIndex (0,5,7),true,(122053/1000000)⟩⟩, .regular ⟨.polynomial 19,[8, 64],⟨areaIndex (0,3,4),true,(348017/500000)⟩⟩,
   .regular ⟨.polynomial 0,[59, 85, 2],⟨areaIndex (0,4,7),false,(567377/1000000)⟩⟩, .regular ⟨.polynomial 14,[86, 2, 70],⟨areaIndex (0,3,5),true,(308053/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[81, 7, 63],⟨areaIndex (0,8,9),true,(75489/250000)⟩⟩, .regular ⟨.polynomial 4,[91, 73, 3, 80, 9],⟨areaIndex (0,3,9),true,(121543/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(121543/1000000)⟩, ⟨areaIndex (0,8,9),true,(75489/250000)⟩, ⟨areaIndex (0,3,5),true,(308053/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(567377/1000000)⟩, ⟨areaIndex (0,3,4),true,(348017/500000)⟩, ⟨areaIndex (0,5,7),true,(122053/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(11779/62500)⟩, ⟨areaIndex (0,8,9),false,(129979/200000)⟩, ⟨areaIndex (4,8,9),true,(68621/500000)⟩,
   ⟨areaIndex (0,7,9),true,(28989/250000)⟩, ⟨areaIndex (2,3,4),false,(180163/250000)⟩, ⟨areaIndex (2,4,5),true,(69837/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 16,[4, 69, 85, 6, 3],⟨areaIndex (3,4,8),true,(144979/1000000)⟩⟩, .regular ⟨.polynomial 5,[86, 16, 85, 70, 4],⟨areaIndex (4,8,9),true,(137459/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 91, 73, 94, 81, 4, 65],⟨areaIndex (2,5,7),true,(72573/500000)⟩⟩, .regular ⟨.polynomial 7,[72, 3, 68, 7, 1, 92, 15],⟨areaIndex (4,7,9),true,(1453/10000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 89, 70, 95, 81, 91, 7],⟨areaIndex (2,5,8),true,(18701/200000)⟩⟩, .regular ⟨.polynomial 17,[9, 70, 79, 88, 5, 74, 67],⟨areaIndex (3,7,8),true,(12027/125000)⟩⟩,
   .regular ⟨.polynomial 18,[69, 91, 5],⟨areaIndex (0,3,8),false,(305431/500000)⟩⟩, .regular ⟨.polynomial 22,[85, 2, 77],⟨areaIndex (2,4,5),true,(55901/200000)⟩⟩,
   .regular ⟨.polynomial 13,[0],⟨areaIndex (2,3,4),false,(144099/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[72, 15, 95, 98, 9, 93],⟨areaIndex (0,7,9),true,(7249/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[13, 79, 93, 95, 94, 6],⟨areaIndex (4,8,9),true,(137571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[73, 0, 12, 96, 73],⟨areaIndex (0,8,9),false,(324783/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(324783/500000)⟩, ⟨areaIndex (4,8,9),true,(137571/1000000)⟩, ⟨areaIndex (0,7,9),true,(7249/62500)⟩,
   ⟨areaIndex (2,3,4),false,(144099/200000)⟩, ⟨areaIndex (2,4,5),true,(55901/200000)⟩, ⟨areaIndex (0,3,8),false,(305431/500000)⟩,
   ⟨areaIndex (3,7,8),true,(12027/125000)⟩, ⟨areaIndex (2,5,8),true,(18701/200000)⟩, ⟨areaIndex (4,7,9),true,(1453/10000)⟩,
   ⟨areaIndex (2,5,7),true,(72573/500000)⟩, ⟨areaIndex (4,8,9),true,(137459/1000000)⟩, ⟨areaIndex (3,4,8),true,(144979/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[0, 77, 2, 95, 16, 11, 86],⟨areaIndex (3,4,7),true,(188619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[74, 0, 59, 95, 106, 15, 100],⟨areaIndex (0,5,7),true,(122081/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 83],⟨areaIndex (0,3,4),true,(348033/500000)⟩⟩, .regular ⟨.polynomial 0,[78, 104, 2],⟨areaIndex (0,4,7),false,(283611/500000)⟩⟩,
   .regular ⟨.polynomial 14,[105, 2, 89],⟨areaIndex (0,3,5),true,(308081/1000000)⟩⟩, .regular ⟨.polynomial 15,[100, 7, 82],⟨areaIndex (0,8,9),true,(9437/31250)⟩⟩,
   .regular ⟨.polynomial 4,[110, 92, 3, 99, 9],⟨areaIndex (0,3,9),true,(60787/500000)⟩⟩, .regular ⟨.polynomial 16,[4, 88, 104, 6, 3],⟨areaIndex (3,4,8),true,(2901/20000)⟩⟩,
   .regular ⟨.polynomial 5,[105, 16, 104, 89, 4],⟨areaIndex (4,8,9),true,(137609/1000000)⟩⟩, .regular ⟨.polynomial 20,[13, 110, 92, 113, 100, 4, 84],⟨areaIndex (2,5,7),true,(72583/500000)⟩⟩,
   .regular ⟨.polynomial 7,[91, 3, 87, 7, 1, 111, 15],⟨areaIndex (4,7,9),true,(14543/100000)⟩⟩, .regular ⟨.polynomial 21,[1, 108, 89, 114, 100, 110, 7],⟨areaIndex (2,5,8),true,(46767/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(46767/500000)⟩, ⟨areaIndex (4,7,9),true,(14543/100000)⟩, ⟨areaIndex (2,5,7),true,(72583/500000)⟩,
   ⟨areaIndex (4,8,9),true,(137609/1000000)⟩, ⟨areaIndex (3,4,8),true,(2901/20000)⟩, ⟨areaIndex (0,3,9),true,(60787/500000)⟩,
   ⟨areaIndex (0,8,9),true,(9437/31250)⟩, ⟨areaIndex (0,3,5),true,(308081/1000000)⟩, ⟨areaIndex (0,4,7),false,(283611/500000)⟩,
   ⟨areaIndex (0,3,4),true,(348033/500000)⟩, ⟨areaIndex (0,5,7),true,(122081/1000000)⟩, ⟨areaIndex (3,4,7),true,(188619/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 17,[9, 89, 98, 107, 5, 93, 86],⟨areaIndex (3,7,8),true,(96223/1000000)⟩⟩, .regular ⟨.polynomial 22,[103, 1, 95],⟨areaIndex (2,4,5),true,(139767/500000)⟩⟩,
   .regular ⟨.polynomial 13,[0],⟨areaIndex (2,3,4),false,(360233/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[90, 14, 113, 116, 8, 111],⟨areaIndex (0,7,9),true,(57997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[12, 97, 111, 113, 112, 5],⟨areaIndex (4,8,9),true,(13763/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[91, 0, 11, 114, 91],⟨areaIndex (0,8,9),false,(649507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[0, 95, 2, 113, 15, 10, 104],⟨areaIndex (3,4,7),true,(37729/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[92, 0, 77, 113, 124, 14, 118],⟨areaIndex (0,5,7),true,(24417/200000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 101],⟨areaIndex (0,3,4),true,(696073/1000000)⟩⟩, .regular ⟨.polynomial 14,[122, 1, 106],⟨areaIndex (0,3,5),true,(61617/200000)⟩⟩,
   .regular ⟨.polynomial 4,[126, 108, 1, 115, 7],⟨areaIndex (0,3,9),true,(121579/1000000)⟩⟩, .regular ⟨.polynomial 17,[2, 100, 109, 118, 0, 104, 97],⟨areaIndex (3,7,8),true,(3007/31250)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(3007/31250)⟩, ⟨areaIndex (0,3,9),true,(121579/1000000)⟩, ⟨areaIndex (0,3,5),true,(61617/200000)⟩,
   ⟨areaIndex (0,3,4),true,(696073/1000000)⟩, ⟨areaIndex (0,5,7),true,(24417/200000)⟩, ⟨areaIndex (3,4,7),true,(37729/200000)⟩,
   ⟨areaIndex (0,8,9),false,(649507/1000000)⟩, ⟨areaIndex (4,8,9),true,(13763/100000)⟩, ⟨areaIndex (0,7,9),true,(57997/500000)⟩,
   ⟨areaIndex (2,3,4),false,(360233/500000)⟩, ⟨areaIndex (2,4,5),true,(139767/500000)⟩, ⟨areaIndex (3,7,8),true,(96223/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 23,[125, 119, 0],⟨areaIndex (0,3,8),true,(17639/62500)⟩⟩, .regular ⟨.polynomial 19,[1, 106],⟨areaIndex (0,3,4),true,(348037/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(348037/500000)⟩, ⟨areaIndex (0,3,8),true,(17639/62500)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(348037/500000)⟩, ⟨areaIndex (0,3,5),true,(61617/200000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(17639/62500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state8.contains) = true := by decide +kernel
  intro e he
  exact hb9 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmmmpStage1
