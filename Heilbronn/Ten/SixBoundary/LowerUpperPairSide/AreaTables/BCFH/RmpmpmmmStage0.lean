module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmpmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(837971/1000000)), ((21139/200000),(57397/100000)), ((53829/125000),(881577/1000000)), ((83193/200000),(907/1000)), ((53829/125000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((142727/1000000),(763437/1000000)), ((119863/1000000),(667273/1000000)), ((21133/200000),(763429/1000000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(180689/250000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,2,4,7,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 9 2 4 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 8 0 4 7 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (0,2,4,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,2,7,8)

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,4,7,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation16 : Relation := .fan (0,3,9) 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .fan (0,4,7) 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .fan (1,2,4) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (1,2,8) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 7 8 0 2 4 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,7,8,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def terms25 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation27 : Relation := .affine (1,2,4,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   clause15_holds S hs,
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 31, 18],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 28, 9],⟨areaIndex (0,4,7),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 33, 9],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 3,[40, 30, 38, 35, 6],⟨areaIndex (0,2,7),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 4,[43, 21, 41, 28, 6],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 5,[42, 21, 1, 23, 4],⟨areaIndex (2,4,7),true,(21307/200000)⟩⟩,
   .regular ⟨.polynomial 6,[43, 15, 37, 0, 4],⟨areaIndex (2,4,8),true,(21451/200000)⟩⟩, .regular ⟨.polynomial 7,[39, 24, 37, 1, 12],⟨areaIndex (4,7,9),true,(113299/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[39, 0, 38, 17, 6],⟨areaIndex (4,8,9),true,(108161/1000000)⟩⟩, .regular ⟨.polynomial 9,[4, 21, 39, 29, 13],⟨areaIndex (2,4,9),true,(93141/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[19, 5, 26, 40, 3, 37, 7],⟨areaIndex (2,4,7),true,(11999/100000)⟩⟩, .regular ⟨.polynomial 11,[43, 26, 38, 4, 41, 27, 10],⟨areaIndex (4,7,9),true,(9027/62500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(9027/62500)⟩, ⟨areaIndex (2,4,7),true,(11999/100000)⟩, ⟨areaIndex (2,4,9),true,(93141/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(108161/1000000)⟩, ⟨areaIndex (4,7,9),true,(113299/1000000)⟩, ⟨areaIndex (2,4,8),true,(21451/200000)⟩,
   ⟨areaIndex (2,4,7),true,(21307/200000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (0,2,7),true,(25703/250000)⟩,
   ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,4,7),false,(694137/1000000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[17, 43, 5],⟨areaIndex (0,2,8),false,(340661/500000)⟩⟩, .regular ⟨.polynomial 13,[9, 41, 29],⟨areaIndex (0,2,8),true,(72203/250000)⟩⟩,
   .regular ⟨.polynomial 14,[17, 41, 2],⟨areaIndex (0,4,7),false,(128541/200000)⟩⟩, .regular ⟨.polynomial 15,[29],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[21, 9, 47, 2, 49, 36, 28],⟨areaIndex (3,8,9),true,(115629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 33, 45, 13, 50, 37, 0],⟨areaIndex (3,7,9),true,(121803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[5, 34, 46, 14, 48, 8, 9],⟨areaIndex (4,7,9),true,(11089/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[4, 28, 47, 50, 52, 31, 1],⟨areaIndex (3,8,9),true,(62041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[5, 29, 48, 51, 50, 1],⟨areaIndex (4,8,9),true,(25219/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[24, 2, 48, 53, 24],⟨areaIndex (0,4,7),false,(609713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[25, 1, 48, 53, 25],⟨areaIndex (0,8,9),false,(330521/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 29, 50, 51, 62, 48, 47],⟨areaIndex (1,2,7),true,(119167/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(119167/1000000)⟩, ⟨areaIndex (0,8,9),false,(330521/500000)⟩, ⟨areaIndex (0,4,7),false,(609713/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(25219/200000)⟩, ⟨areaIndex (3,8,9),true,(62041/500000)⟩, ⟨areaIndex (4,7,9),true,(11089/62500)⟩,
   ⟨areaIndex (3,7,9),true,(121803/1000000)⟩, ⟨areaIndex (3,8,9),true,(115629/1000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (0,4,7),false,(128541/200000)⟩, ⟨areaIndex (0,2,8),true,(72203/250000)⟩, ⟨areaIndex (0,2,8),false,(340661/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[24, 34, 35, 37, 58, 56, 53],⟨areaIndex (0,7,8),true,(61309/500000)⟩⟩, .regular ⟨.polynomial 16,[59, 52, 7],⟨areaIndex (0,3,9),true,(307803/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[57, 1, 35],⟨areaIndex (0,4,7),true,(154309/500000)⟩⟩, .regular ⟨.polynomial 18,[3, 50, 16],⟨areaIndex (1,2,4),true,(332157/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 50, 44],⟨areaIndex (1,2,8),true,(305167/1000000)⟩⟩, .regular ⟨.polynomial 3,[66, 56, 24, 2, 32],⟨areaIndex (0,2,7),true,(106409/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[69, 49, 66, 2, 35],⟨areaIndex (1,2,5),true,(27063/250000)⟩⟩, .regular ⟨.polynomial 4,[70, 21, 68, 55, 33],⟨areaIndex (0,2,9),true,(94349/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 22, 56, 51, 34],⟨areaIndex (2,5,9),true,(4809/50000)⟩⟩, .regular ⟨.polynomial 22,[54, 0, 53, 52, 17],⟨areaIndex (2,4,9),true,(52657/500000)⟩⟩,
   .regular ⟨.polynomial 6,[71, 43, 65, 23, 12],⟨areaIndex (2,4,8),true,(62079/500000)⟩⟩, .regular ⟨.polynomial 8,[66, 16, 65, 44, 13],⟨areaIndex (4,8,9),true,(66459/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(66459/500000)⟩, ⟨areaIndex (2,4,8),true,(62079/500000)⟩, ⟨areaIndex (2,4,9),true,(52657/500000)⟩,
   ⟨areaIndex (2,5,9),true,(4809/50000)⟩, ⟨areaIndex (0,2,9),true,(94349/1000000)⟩, ⟨areaIndex (1,2,5),true,(27063/250000)⟩,
   ⟨areaIndex (0,2,7),true,(106409/1000000)⟩, ⟨areaIndex (1,2,8),true,(305167/1000000)⟩, ⟨areaIndex (1,2,4),true,(332157/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(154309/500000)⟩, ⟨areaIndex (0,3,9),true,(307803/1000000)⟩, ⟨areaIndex (0,7,8),true,(61309/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 10,[45, 4, 52, 66, 1, 63, 13],⟨areaIndex (2,4,7),true,(128377/1000000)⟩⟩, .regular ⟨.polynomial 23,[3, 12, 67, 53, 5, 46, 42],⟨areaIndex (7,8,9),true,(97813/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[43, 69, 3],⟨areaIndex (0,2,8),false,(664419/1000000)⟩⟩, .regular ⟨.polynomial 13,[9, 14, 55],⟨areaIndex (0,2,8),true,(322027/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[15, 67, 2],⟨areaIndex (0,8,9),true,(313431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[46, 6, 72, 1, 77, 42],⟨areaIndex (2,5,8),false,(325661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[3, 58, 17, 12, 16, 62, 22],⟨areaIndex (3,7,9),true,(32011/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[4, 59, 18, 13, 73, 9, 7],⟨areaIndex (4,7,9),true,(96067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[22, 53, 19, 75, 18, 56, 1],⟨areaIndex (3,8,9),true,(131109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[23, 54, 20, 76, 75, 1],⟨areaIndex (4,8,9),true,(67581/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[49, 2, 73, 19, 49],⟨areaIndex (0,4,7),false,(595003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[50, 1, 6, 78, 50],⟨areaIndex (0,8,9),false,(26079/40000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(26079/40000)⟩, ⟨areaIndex (0,4,7),false,(595003/1000000)⟩, ⟨areaIndex (4,8,9),true,(67581/500000)⟩,
   ⟨areaIndex (3,8,9),true,(131109/1000000)⟩, ⟨areaIndex (4,7,9),true,(96067/500000)⟩, ⟨areaIndex (3,7,9),true,(32011/250000)⟩,
   ⟨areaIndex (2,5,8),false,(325661/500000)⟩, ⟨areaIndex (0,8,9),true,(313431/1000000)⟩, ⟨areaIndex (0,2,8),true,(322027/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(664419/1000000)⟩, ⟨areaIndex (7,8,9),true,(97813/1000000)⟩, ⟨areaIndex (2,4,7),true,(128377/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 10, 75, 23, 87, 19, 72],⟨areaIndex (1,2,7),true,(1926/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[49, 59, 60, 62, 83, 22, 78],⟨areaIndex (0,7,8),true,(63667/500000)⟩⟩,
   .regular ⟨.polynomial 25,[59, 12],⟨areaIndex (0,4,9),true,(697663/1000000)⟩⟩, .regular ⟨.polynomial 16,[85, 78, 8],⟨areaIndex (0,3,9),true,(78511/250000)⟩⟩,
   .regular ⟨.polynomial 17,[83, 2, 61],⟨areaIndex (0,4,7),true,(156667/500000)⟩⟩, .regular ⟨.polynomial 18,[4, 76, 16],⟨areaIndex (1,2,4),true,(344641/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 76, 70],⟨areaIndex (1,2,8),true,(19329/62500)⟩⟩, .regular ⟨.polynomial 3,[92, 82, 23, 2, 58],⟨areaIndex (0,2,7),true,(2673/25000)⟩⟩,
   .regular ⟨.polynomial 20,[95, 75, 92, 2, 61],⟨areaIndex (1,2,5),true,(109569/1000000)⟩⟩, .regular ⟨.polynomial 4,[96, 23, 94, 81, 59],⟨areaIndex (0,2,9),true,(1497/15625)⟩⟩,
   .regular ⟨.polynomial 21,[1, 24, 82, 77, 60],⟨areaIndex (2,5,9),true,(98057/1000000)⟩⟩, .regular ⟨.polynomial 22,[80, 0, 79, 78, 43],⟨areaIndex (2,4,9),true,(105623/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(105623/1000000)⟩, ⟨areaIndex (2,5,9),true,(98057/1000000)⟩, ⟨areaIndex (0,2,9),true,(1497/15625)⟩,
   ⟨areaIndex (1,2,5),true,(109569/1000000)⟩, ⟨areaIndex (0,2,7),true,(2673/25000)⟩, ⟨areaIndex (1,2,8),true,(19329/62500)⟩,
   ⟨areaIndex (1,2,4),true,(344641/1000000)⟩, ⟨areaIndex (0,4,7),true,(156667/500000)⟩, ⟨areaIndex (0,3,9),true,(78511/250000)⟩,
   ⟨areaIndex (0,4,9),true,(697663/1000000)⟩, ⟨areaIndex (0,7,8),true,(63667/500000)⟩, ⟨areaIndex (1,2,7),true,(1926/15625)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 6,[97, 69, 91, 23, 13],⟨areaIndex (2,4,8),true,(64269/500000)⟩⟩, .regular ⟨.polynomial 8,[92, 17, 10, 70, 14],⟨areaIndex (4,8,9),true,(34769/250000)⟩⟩,
   .regular ⟨.polynomial 10,[71, 4, 78, 11, 1, 89, 14],⟨areaIndex (2,4,7),true,(65759/500000)⟩⟩, .regular ⟨.polynomial 23,[3, 13, 12, 79, 5, 72, 68],⟨areaIndex (7,8,9),true,(98961/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[69, 95, 3],⟨areaIndex (0,2,8),false,(660039/1000000)⟩⟩, .regular ⟨.polynomial 13,[9, 15, 81],⟨areaIndex (0,2,8),true,(163627/500000)⟩⟩,
   .regular ⟨.polynomial 24,[16, 93, 2],⟨areaIndex (0,8,9),true,(63859/200000)⟩⟩, .support 26 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [12, 25] ⟨areaIndex (1,2,5),true,(56181/500000)⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[73, 7, 99, 2, 104, 69],⟨areaIndex (2,5,8),false,(8081/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 85, 19, 13, 17, 89, 24],⟨areaIndex (3,7,9),true,(65159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[5, 86, 20, 14, 19, 10, 8],⟨areaIndex (4,7,9),true,(9723/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[24, 80, 21, 102, 19, 83, 1],⟨areaIndex (3,8,9),true,(66691/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(66691/500000)⟩, ⟨areaIndex (4,7,9),true,(9723/50000)⟩, ⟨areaIndex (3,7,9),true,(65159/500000)⟩,
   ⟨areaIndex (2,5,8),false,(8081/12500)⟩, ⟨areaIndex (1,2,5),true,(56181/500000)⟩, ⟨areaIndex (0,8,9),true,(63859/200000)⟩,
   ⟨areaIndex (0,2,8),true,(163627/500000)⟩, ⟨areaIndex (0,2,8),false,(660039/1000000)⟩, ⟨areaIndex (7,8,9),true,(98961/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(65759/500000)⟩, ⟨areaIndex (4,8,9),true,(34769/250000)⟩, ⟨areaIndex (2,4,8),true,(64269/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[25, 81, 22, 103, 21, 1],⟨areaIndex (4,8,9),true,(1743/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[76, 2, 100, 20, 76],⟨areaIndex (0,4,7),false,(592677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[77, 1, 7, 105, 77],⟨areaIndex (0,8,9),false,(647697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 11, 102, 25, 114, 20, 99],⟨areaIndex (1,2,7),true,(31013/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[76, 86, 87, 89, 110, 23, 105],⟨areaIndex (0,7,8),true,(25617/200000)⟩⟩, .regular ⟨.polynomial 25,[86, 13],⟨areaIndex (0,4,9),true,(698811/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[112, 105, 8],⟨areaIndex (0,3,9),true,(158159/500000)⟩⟩, .regular ⟨.polynomial 17,[110, 2, 88],⟨areaIndex (0,4,7),true,(62817/200000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 102, 96],⟨areaIndex (1,2,8),true,(77513/250000)⟩⟩, .regular ⟨.polynomial 3,[118, 108, 23, 1, 84],⟨areaIndex (0,2,7),true,(107521/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[121, 22, 119, 106, 84],⟨areaIndex (0,2,9),true,(19169/200000)⟩⟩, .regular ⟨.polynomial 21,[15, 23, 107, 102, 85],⟨areaIndex (2,5,9),true,(98481/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(98481/1000000)⟩, ⟨areaIndex (0,2,9),true,(19169/200000)⟩, ⟨areaIndex (0,2,7),true,(107521/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(77513/250000)⟩, ⟨areaIndex (0,4,7),true,(62817/200000)⟩, ⟨areaIndex (0,3,9),true,(158159/500000)⟩,
   ⟨areaIndex (0,4,9),true,(698811/1000000)⟩, ⟨areaIndex (0,7,8),true,(25617/200000)⟩, ⟨areaIndex (1,2,7),true,(31013/250000)⟩,
   ⟨areaIndex (0,8,9),false,(647697/1000000)⟩, ⟨areaIndex (0,4,7),false,(592677/1000000)⟩, ⟨areaIndex (4,8,9),true,(1743/12500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 22,[105, 0, 104, 103, 68],⟨areaIndex (2,4,9),true,(26423/250000)⟩⟩, .regular ⟨.polynomial 6,[122, 94, 116, 22, 11],⟨areaIndex (2,4,8),true,(2024/15625)⟩⟩,
   .regular ⟨.polynomial 8,[117, 15, 8, 95, 12],⟨areaIndex (4,8,9),true,(140167/1000000)⟩⟩, .regular ⟨.polynomial 10,[96, 4, 103, 9, 1, 114, 12],⟨areaIndex (2,4,7),true,(1327/10000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 11, 10, 104, 5, 97, 93],⟨areaIndex (7,8,9),true,(49593/500000)⟩⟩, .regular ⟨.polynomial 12,[94, 120, 3],⟨areaIndex (0,2,8),false,(659041/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 13, 106],⟨areaIndex (0,2,8),true,(164303/500000)⟩⟩, .regular ⟨.polynomial 24,[14, 118, 2],⟨areaIndex (0,8,9),true,(320271/1000000)⟩⟩,
   .support 26 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [11, 23] ⟨areaIndex (1,2,5),true,(28529/250000)⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[98, 7, 124, 2, 129, 94],⟨areaIndex (2,5,8),false,(10084/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 110, 17, 12, 15, 114, 22],⟨areaIndex (3,7,9),true,(131101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[5, 111, 18, 13, 17, 10, 8],⟨areaIndex (4,7,9),true,(195013/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(195013/1000000)⟩, ⟨areaIndex (3,7,9),true,(131101/1000000)⟩, ⟨areaIndex (2,5,8),false,(10084/15625)⟩,
   ⟨areaIndex (1,2,5),true,(28529/250000)⟩, ⟨areaIndex (0,8,9),true,(320271/1000000)⟩, ⟨areaIndex (0,2,8),true,(164303/500000)⟩,
   ⟨areaIndex (0,2,8),false,(659041/1000000)⟩, ⟨areaIndex (7,8,9),true,(49593/500000)⟩, ⟨areaIndex (2,4,7),true,(1327/10000)⟩,
   ⟨areaIndex (4,8,9),true,(140167/1000000)⟩, ⟨areaIndex (2,4,8),true,(2024/15625)⟩, ⟨areaIndex (2,4,9),true,(26423/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[22, 105, 19, 127, 17, 108, 1],⟨areaIndex (3,8,9),true,(6701/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[23, 106, 20, 128, 19, 1],⟨areaIndex (4,8,9),true,(70127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[101, 2, 125, 18, 101],⟨areaIndex (0,4,7),false,(148031/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[102, 1, 7, 130, 102],⟨areaIndex (0,8,9),false,(646883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 11, 127, 23, 139, 19, 124],⟨areaIndex (1,2,7),true,(31051/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[101, 111, 112, 114, 135, 21, 130],⟨areaIndex (0,7,8),true,(32051/250000)⟩⟩,
   .regular ⟨.polynomial 25,[111, 13],⟨areaIndex (0,4,9),true,(174759/250000)⟩⟩, .regular ⟨.polynomial 16,[137, 130, 8],⟨areaIndex (0,3,9),true,(317101/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[135, 2, 113],⟨areaIndex (0,4,7),true,(78551/250000)⟩⟩, .regular ⟨.polynomial 19,[4, 127, 121],⟨areaIndex (1,2,8),true,(77551/250000)⟩⟩,
   .regular ⟨.polynomial 3,[143, 133, 23, 1, 109],⟨areaIndex (0,2,7),true,(107547/1000000)⟩⟩, .regular ⟨.polynomial 4,[146, 22, 144, 131, 109],⟨areaIndex (0,2,9),true,(95853/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(95853/1000000)⟩, ⟨areaIndex (0,2,7),true,(107547/1000000)⟩, ⟨areaIndex (1,2,8),true,(77551/250000)⟩,
   ⟨areaIndex (0,4,7),true,(78551/250000)⟩, ⟨areaIndex (0,3,9),true,(317101/1000000)⟩, ⟨areaIndex (0,4,9),true,(174759/250000)⟩,
   ⟨areaIndex (0,7,8),true,(32051/250000)⟩, ⟨areaIndex (1,2,7),true,(31051/250000)⟩, ⟨areaIndex (0,8,9),false,(646883/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(148031/250000)⟩, ⟨areaIndex (4,8,9),true,(70127/500000)⟩, ⟨areaIndex (3,8,9),true,(6701/50000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 21,[15, 23, 132, 127, 110],⟨areaIndex (2,5,9),true,(9873/100000)⟩⟩, .regular ⟨.polynomial 22,[130, 0, 129, 128, 93],⟨areaIndex (2,4,9),true,(105733/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[147, 119, 141, 22, 11],⟨areaIndex (2,4,8),true,(64921/500000)⟩⟩, .regular ⟨.polynomial 8,[142, 15, 8, 120, 12],⟨areaIndex (4,8,9),true,(7021/50000)⟩⟩,
   .regular ⟨.polynomial 10,[121, 4, 128, 9, 1, 139, 12],⟨areaIndex (2,4,7),true,(26589/200000)⟩⟩, .regular ⟨.polynomial 23,[3, 11, 10, 129, 5, 122, 118],⟨areaIndex (7,8,9),true,(99231/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[119, 145, 3],⟨areaIndex (0,2,8),false,(131747/200000)⟩⟩, .regular ⟨.polynomial 13,[8, 13, 131],⟨areaIndex (0,2,8),true,(328751/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[14, 143, 2],⟨areaIndex (0,8,9),true,(64087/200000)⟩⟩, .support 26 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [11, 23] ⟨areaIndex (1,2,5),true,(57253/500000)⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[123, 7, 149, 2, 154, 119],⟨areaIndex (2,5,8),false,(322519/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 135, 17, 12, 15, 139, 22],⟨areaIndex (3,7,9),true,(26267/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(26267/200000)⟩, ⟨areaIndex (2,5,8),false,(322519/500000)⟩, ⟨areaIndex (1,2,5),true,(57253/500000)⟩,
   ⟨areaIndex (0,8,9),true,(64087/200000)⟩, ⟨areaIndex (0,2,8),true,(328751/1000000)⟩, ⟨areaIndex (0,2,8),false,(131747/200000)⟩,
   ⟨areaIndex (7,8,9),true,(99231/1000000)⟩, ⟨areaIndex (2,4,7),true,(26589/200000)⟩, ⟨areaIndex (4,8,9),true,(7021/50000)⟩,
   ⟨areaIndex (2,4,8),true,(64921/500000)⟩, ⟨areaIndex (2,4,9),true,(105733/1000000)⟩, ⟨areaIndex (2,5,9),true,(9873/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[5, 136, 18, 13, 17, 10, 8],⟨areaIndex (4,7,9),true,(97579/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[22, 130, 19, 152, 17, 133, 1],⟨areaIndex (3,8,9),true,(67109/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[23, 131, 20, 153, 19, 1],⟨areaIndex (4,8,9),true,(140443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[126, 2, 150, 18, 126],⟨areaIndex (0,4,7),false,(591979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[127, 1, 7, 155, 127],⟨areaIndex (0,8,9),false,(323347/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 11, 152, 23, 164, 19, 149],⟨areaIndex (1,2,7),true,(24847/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[126, 136, 137, 139, 160, 21, 155],⟨areaIndex (0,7,8),true,(128223/1000000)⟩⟩, .regular ⟨.polynomial 25,[136, 13],⟨areaIndex (0,4,9),true,(699081/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[162, 155, 8],⟨areaIndex (0,3,9),true,(63467/200000)⟩⟩, .regular ⟨.polynomial 17,[160, 2, 138],⟨areaIndex (0,4,7),true,(314223/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 152, 146],⟨areaIndex (1,2,8),true,(62047/200000)⟩⟩, .regular ⟨.polynomial 3,[168, 158, 23, 1, 134],⟨areaIndex (0,2,7),true,(3361/31250)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(3361/31250)⟩, ⟨areaIndex (1,2,8),true,(62047/200000)⟩, ⟨areaIndex (0,4,7),true,(314223/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(63467/200000)⟩, ⟨areaIndex (0,4,9),true,(699081/1000000)⟩, ⟨areaIndex (0,7,8),true,(128223/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(24847/200000)⟩, ⟨areaIndex (0,8,9),false,(323347/500000)⟩, ⟨areaIndex (0,4,7),false,(591979/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(140443/1000000)⟩, ⟨areaIndex (3,8,9),true,(67109/500000)⟩, ⟨areaIndex (4,7,9),true,(97579/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 4,[171, 22, 169, 156, 134],⟨areaIndex (0,2,9),true,(47929/500000)⟩⟩, .regular ⟨.polynomial 21,[15, 23, 157, 152, 135],⟨areaIndex (2,5,9),true,(98789/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[155, 0, 154, 153, 118],⟨areaIndex (2,4,9),true,(105743/1000000)⟩⟩, .regular ⟨.polynomial 6,[172, 144, 166, 22, 11],⟨areaIndex (2,4,8),true,(129913/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[167, 15, 8, 145, 12],⟨areaIndex (4,8,9),true,(28097/200000)⟩⟩, .regular ⟨.polynomial 10,[146, 4, 153, 9, 1, 164, 12],⟨areaIndex (2,4,7),true,(133001/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 11, 10, 154, 5, 147, 143],⟨areaIndex (7,8,9),true,(2481/25000)⟩⟩, .regular ⟨.polynomial 12,[144, 170, 3],⟨areaIndex (0,2,8),false,(82333/125000)⟩⟩,
   .regular ⟨.polynomial 24,[13, 167, 1],⟨areaIndex (0,8,9),true,(320463/1000000)⟩⟩, .support 26 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [10, 22] ⟨areaIndex (1,2,5),true,(5731/50000)⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[2, 158, 15, 10, 13, 162, 20],⟨areaIndex (3,7,9),true,(26281/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[3, 159, 16, 11, 15, 8, 6],⟨areaIndex (4,7,9),true,(24399/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(24399/125000)⟩, ⟨areaIndex (3,7,9),true,(26281/200000)⟩, ⟨areaIndex (1,2,5),true,(5731/50000)⟩,
   ⟨areaIndex (0,8,9),true,(320463/1000000)⟩, ⟨areaIndex (0,2,8),false,(82333/125000)⟩, ⟨areaIndex (7,8,9),true,(2481/25000)⟩,
   ⟨areaIndex (2,4,7),true,(133001/1000000)⟩, ⟨areaIndex (4,8,9),true,(28097/200000)⟩, ⟨areaIndex (2,4,8),true,(129913/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(105743/1000000)⟩, ⟨areaIndex (2,5,9),true,(98789/1000000)⟩, ⟨areaIndex (0,2,9),true,(47929/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[20, 153, 17, 175, 15, 156, 1],⟨areaIndex (3,8,9),true,(33569/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[21, 154, 18, 176, 17, 1],⟨areaIndex (4,8,9),true,(14049/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,2, false⟩,[149, 2, 173, 16, 183, 13],⟨areaIndex (0,2,7),true,(53777/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[150, 3, 174, 17, 150],⟨areaIndex (0,4,7),false,(118389/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[151, 2, 7, 179, 151],⟨areaIndex (0,8,9),false,(646647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 10, 176, 22, 188, 18, 173],⟨areaIndex (1,2,7),true,(62121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[150, 160, 161, 163, 184, 20, 179],⟨areaIndex (0,7,8),true,(64113/500000)⟩⟩, .regular ⟨.polynomial 25,[160, 12],⟨areaIndex (0,4,9),true,(69909/100000)⟩⟩,
   .regular ⟨.polynomial 16,[186, 179, 9],⟨areaIndex (0,3,9),true,(63481/200000)⟩⟩, .regular ⟨.polynomial 17,[184, 2, 162],⟨areaIndex (0,4,7),true,(157113/500000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 176, 170],⟨areaIndex (1,2,8),true,(155121/500000)⟩⟩, .regular ⟨.polynomial 4,[194, 20, 192, 179, 157],⟨areaIndex (0,2,9),true,(4793/50000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(4793/50000)⟩, ⟨areaIndex (1,2,8),true,(155121/500000)⟩, ⟨areaIndex (0,4,7),true,(157113/500000)⟩,
   ⟨areaIndex (0,3,9),true,(63481/200000)⟩, ⟨areaIndex (0,4,9),true,(69909/100000)⟩, ⟨areaIndex (0,7,8),true,(64113/500000)⟩,
   ⟨areaIndex (1,2,7),true,(62121/500000)⟩, ⟨areaIndex (0,8,9),false,(646647/1000000)⟩, ⟨areaIndex (0,4,7),false,(118389/200000)⟩,
   ⟨areaIndex (0,2,7),true,(53777/500000)⟩, ⟨areaIndex (4,8,9),true,(14049/100000)⟩, ⟨areaIndex (3,8,9),true,(33569/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 21,[14, 21, 180, 175, 158],⟨areaIndex (2,5,9),true,(49403/500000)⟩⟩, .regular ⟨.polynomial 22,[178, 0, 177, 176, 141],⟨areaIndex (2,4,9),true,(52873/500000)⟩⟩,
   .regular ⟨.polynomial 6,[195, 167, 189, 20, 10],⟨areaIndex (2,4,8),true,(129929/1000000)⟩⟩, .regular ⟨.polynomial 8,[190, 15, 7, 168, 11],⟨areaIndex (4,8,9),true,(140499/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[169, 4, 176, 8, 1, 187, 11],⟨areaIndex (2,4,7),true,(66507/500000)⟩⟩, .regular ⟨.polynomial 23,[3, 10, 9, 177, 5, 170, 166],⟨areaIndex (7,8,9),true,(49621/500000)⟩⟩,
   .regular ⟨.polynomial 12,[167, 193, 3],⟨areaIndex (0,2,8),false,(82331/125000)⟩⟩, .regular ⟨.polynomial 24,[12, 190, 1],⟨areaIndex (0,8,9),true,(80117/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[1, 180, 13, 17, 11, 184, 19],⟨areaIndex (3,7,9),true,(5257/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[2, 181, 14, 18, 13, 7, 5],⟨areaIndex (4,7,9),true,(122/625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[18, 175, 15, 197, 13, 178, 1],⟨areaIndex (3,8,9),true,(134293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[19, 176, 16, 198, 15, 1],⟨areaIndex (4,8,9),true,(140501/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(140501/1000000)⟩, ⟨areaIndex (3,8,9),true,(134293/1000000)⟩, ⟨areaIndex (4,7,9),true,(122/625)⟩,
   ⟨areaIndex (3,7,9),true,(5257/40000)⟩, ⟨areaIndex (0,8,9),true,(80117/250000)⟩, ⟨areaIndex (0,2,8),false,(82331/125000)⟩,
   ⟨areaIndex (7,8,9),true,(49621/500000)⟩, ⟨areaIndex (2,4,7),true,(66507/500000)⟩, ⟨areaIndex (4,8,9),true,(140499/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(129929/1000000)⟩, ⟨areaIndex (2,4,9),true,(52873/500000)⟩, ⟨areaIndex (2,5,9),true,(49403/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,0,2, false⟩,[171, 2, 195, 14, 205, 12],⟨areaIndex (0,2,7),true,(21511/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[172, 3, 196, 15, 172],⟨areaIndex (0,4,7),false,(591937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[173, 2, 6, 201, 173],⟨areaIndex (0,8,9),false,(161659/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 9, 198, 20, 210, 16, 195],⟨areaIndex (1,2,7),true,(31061/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[172, 182, 183, 185, 206, 18, 201],⟨areaIndex (0,7,8),true,(128227/1000000)⟩⟩, .regular ⟨.polynomial 25,[182, 11],⟨areaIndex (0,4,9),true,(174773/250000)⟩⟩,
   .regular ⟨.polynomial 16,[208, 201, 9],⟨areaIndex (0,3,9),true,(12697/40000)⟩⟩, .regular ⟨.polynomial 17,[206, 2, 184],⟨areaIndex (0,4,7),true,(314227/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[213, 185, 207, 15, 6],⟨areaIndex (2,4,8),true,(129933/1000000)⟩⟩, .regular ⟨.polynomial 8,[208, 11, 3, 186, 7],⟨areaIndex (4,8,9),true,(140503/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[187, 22, 194, 4, 1, 205, 7],⟨areaIndex (2,4,7),true,(66509/500000)⟩⟩, .regular ⟨.polynomial 12,[184, 210, 2],⟨areaIndex (0,2,8),false,(164661/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(164661/250000)⟩, ⟨areaIndex (2,4,7),true,(66509/500000)⟩, ⟨areaIndex (4,8,9),true,(140503/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(129933/1000000)⟩, ⟨areaIndex (0,4,7),true,(314227/1000000)⟩, ⟨areaIndex (0,3,9),true,(12697/40000)⟩,
   ⟨areaIndex (0,4,9),true,(174773/250000)⟩, ⟨areaIndex (0,7,8),true,(128227/1000000)⟩, ⟨areaIndex (1,2,7),true,(31061/250000)⟩,
   ⟨areaIndex (0,8,9),false,(161659/250000)⟩, ⟨areaIndex (0,4,7),false,(591937/1000000)⟩, ⟨areaIndex (0,2,7),true,(21511/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 27,[8, 203, 1],⟨areaIndex (1,2,4),true,(175131/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[1, 197, 8, 12, 6, 201, 14],⟨areaIndex (3,7,9),true,(131431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[2, 198, 9, 13, 8, 24, 4],⟨areaIndex (4,7,9),true,(195201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[13, 192, 10, 214, 8, 195, 1],⟨areaIndex (3,8,9),true,(134297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[187, 1, 211, 8, 187],⟨areaIndex (0,4,7),false,(9249/15625)⟩⟩, .regular ⟨.polynomial 16,[219, 212, 3],⟨areaIndex (0,3,9),true,(317431/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[223, 195, 217, 7, 1],⟨areaIndex (2,4,8),true,(64967/500000)⟩⟩, .regular ⟨.polynomial 12,[192, 218, 0],⟨areaIndex (0,2,8),false,(658643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[0, 204, 15, 19, 2, 208, 4],⟨areaIndex (3,7,9),true,(131433/1000000)⟩⟩, .regular ⟨.polynomial 16,[223, 216, 0],⟨areaIndex (0,3,9),true,(317433/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(317433/1000000)⟩, ⟨areaIndex (3,7,9),true,(131433/1000000)⟩, ⟨areaIndex (0,2,8),false,(658643/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(64967/500000)⟩, ⟨areaIndex (0,3,9),true,(317431/1000000)⟩, ⟨areaIndex (0,4,7),false,(9249/15625)⟩,
   ⟨areaIndex (3,8,9),true,(134297/1000000)⟩, ⟨areaIndex (4,7,9),true,(195201/1000000)⟩, ⟨areaIndex (3,7,9),true,(131431/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(175131/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(317433/1000000)⟩, ⟨areaIndex (0,4,9),true,(174773/250000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(175131/500000)⟩, ⟨areaIndex (1,2,7),true,(31061/250000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(66509/500000)⟩,
   ⟨areaIndex (2,4,8),true,(64967/500000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state15.contains) = true := by decide +kernel
  intro e he
  exact hb16 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpmmmStage0
