module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21133/200000),(907/1000)), ((119863/1000000),(448587/500000)), ((21133/200000),(907/1000)), ((119863/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(119149/157000))]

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
   Bracket.fact (2,4,7) true, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (3,5,7) true, Bracket.fact (0,3,8) true,
   Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩]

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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (173907727/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179868435341/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (14375809/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,3,4,7,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 3 2 7 8 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 7 0 3 4 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 7 0 3 4 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 7 0 2 4 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 8 0 3 4 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,2,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,4,8,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,7,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (2,7,8,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def terms20 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms21 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (2,8,9) 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨4,0,3,7,9⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨9,2,3,4,8⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 0 3 2 4 8 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 0 3 4 7 8 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 0 7 2 3 4 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 3 4 0 2 8 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 7 9 0 2 4 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 8 9 0 2 3 4

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 8 9 0 2 3 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 8 9 0 3 4 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,3,4,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,4,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 9],⟨areaIndex (4,7,8),false,(248991/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 22, 15],⟨areaIndex (0,2,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 27, 23],⟨areaIndex (3,4,8),false,(476841/1000000)⟩⟩, .regular ⟨.polynomial 3,[32, 24, 31, 28, 6],⟨areaIndex (0,2,8),true,(126653/500000)⟩⟩,
   .regular ⟨.polynomial 3,[2, 7, 33, 25, 32],⟨areaIndex (0,3,8),false,(9257/15625)⟩⟩, .regular ⟨.polynomial 4,[31, 25, 29, 27, 8],⟨areaIndex (0,7,9),true,(106603/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[35, 16, 33, 23, 7],⟨areaIndex (0,3,9),true,(49413/500000)⟩⟩, .regular ⟨.polynomial 6,[35, 17, 34, 20, 9],⟨areaIndex (2,3,4),true,(146663/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[31, 22, 29, 24, 12],⟨areaIndex (4,5,8),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 8,[30, 22, 29, 23, 13],⟨areaIndex (4,8,9),true,(114723/500000)⟩⟩,
   .regular ⟨.polynomial 9,[24, 17, 22, 1, 9],⟨areaIndex (2,5,8),true,(71273/500000)⟩⟩, .regular ⟨.polynomial 10,[23, 4, 17, 40, 22, 37, 6],⟨areaIndex (2,7,9),true,(11927/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(11927/125000)⟩, ⟨areaIndex (2,5,8),true,(71273/500000)⟩, ⟨areaIndex (4,8,9),true,(114723/500000)⟩,
   ⟨areaIndex (4,5,8),true,(25661/250000)⟩, ⟨areaIndex (2,3,4),true,(146663/1000000)⟩, ⟨areaIndex (0,3,9),true,(49413/500000)⟩,
   ⟨areaIndex (0,7,9),true,(106603/1000000)⟩, ⟨areaIndex (0,3,8),false,(9257/15625)⟩, ⟨areaIndex (0,2,8),true,(126653/500000)⟩,
   ⟨areaIndex (3,4,8),false,(476841/1000000)⟩, ⟨areaIndex (0,2,8),false,(509577/1000000)⟩, ⟨areaIndex (4,7,8),false,(248991/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[39, 24, 33, 30, 37, 27, 9],⟨areaIndex (0,2,7),true,(41581/200000)⟩⟩, .regular ⟨.polynomial 12,[40, 1, 23, 0, 6, 28, 15],⟨areaIndex (2,3,7),true,(107647/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[42, 23, 28, 40, 35, 0, 12],⟨areaIndex (3,4,7),true,(98611/500000)⟩⟩, .regular ⟨.polynomial 14,[42, 21, 25, 34, 8, 23, 17],⟨areaIndex (3,7,8),true,(93601/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[20, 12, 37],⟨areaIndex (2,4,8),false,(535271/1000000)⟩⟩, .regular ⟨.polynomial 16,[43, 36, 1],⟨areaIndex (0,3,8),true,(279601/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[39, 20, 8],⟨areaIndex (0,8,9),false,(557691/1000000)⟩⟩, .regular ⟨.polynomial 18,[38, 13, 25],⟨areaIndex (0,8,9),true,(292603/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[32, 8, 26],⟨areaIndex (2,8,9),true,(35177/125000)⟩⟩, .support 20 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [0, 2] ⟨areaIndex (0,2,9),true,(128001/1000000)⟩,
   .support 21 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [1, 5] ⟨areaIndex (2,4,9),true,(16771/125000)⟩, .regular ⟨.polynomial 22,[15],⟨areaIndex (2,4,5),false,(853337/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(853337/1000000)⟩, ⟨areaIndex (2,4,9),true,(16771/125000)⟩, ⟨areaIndex (0,2,9),true,(128001/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(35177/125000)⟩, ⟨areaIndex (0,8,9),true,(292603/1000000)⟩, ⟨areaIndex (0,8,9),false,(557691/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(279601/1000000)⟩, ⟨areaIndex (2,4,8),false,(535271/1000000)⟩, ⟨areaIndex (3,7,8),true,(93601/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(98611/500000)⟩, ⟨areaIndex (2,3,7),true,(107647/1000000)⟩, ⟨areaIndex (0,2,7),true,(41581/200000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[40],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,3, true⟩,[29, 39, 46, 21, 54, 28],⟨areaIndex (0,3,8),false,(46639/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[30, 40, 47, 22, 4, 28],⟨areaIndex (0,8,9),false,(247621/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[31, 41, 48, 23, 54, 19],⟨areaIndex (3,4,8),true,(235107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[32, 42, 49, 24, 48, 5],⟨areaIndex (4,8,9),true,(233789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[32, 14, 51, 55, 22, 49],⟨areaIndex (0,7,9),true,(108517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, false⟩,[33, 2, 51, 12, 59, 58],⟨areaIndex (0,2,8),true,(126899/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[34, 3, 52, 13, 35, 23],⟨areaIndex (2,4,8),false,(239269/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[35, 4, 53, 14, 34, 42],⟨areaIndex (4,8,9),false,(48361/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[7, 17, 52, 59, 11, 50, 12],⟨areaIndex (2,7,9),true,(27519/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,3, true⟩,[36, 5, 14, 55, 39, 9, 51],⟨areaIndex (2,3,8),false,(597229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[8, 41, 5, 54, 62, 7, 45],⟨areaIndex (3,4,7),true,(118499/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(118499/500000)⟩, ⟨areaIndex (2,3,8),false,(597229/1000000)⟩, ⟨areaIndex (2,7,9),true,(27519/200000)⟩,
   ⟨areaIndex (4,8,9),false,(48361/100000)⟩, ⟨areaIndex (2,4,8),false,(239269/500000)⟩, ⟨areaIndex (0,2,8),true,(126899/500000)⟩,
   ⟨areaIndex (0,7,9),true,(108517/1000000)⟩, ⟨areaIndex (4,8,9),true,(233789/1000000)⟩, ⟨areaIndex (3,4,8),true,(235107/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(247621/500000)⟩, ⟨areaIndex (0,3,8),false,(46639/100000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[1, 20, 48, 22, 64, 63, 57],⟨areaIndex (0,4,7),true,(280779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[13, 28, 26, 51, 12, 37],⟨areaIndex (3,4,8),false,(56629/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[14, 29, 27, 52, 14],⟨areaIndex (4,5,8),false,(431791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[7, 47, 51, 54, 14, 1],⟨areaIndex (3,4,7),false,(67283/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[8, 48, 52, 55, 16, 1],⟨areaIndex (4,5,7),false,(302787/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[0, 48, 49, 32, 41, 1],⟨areaIndex (3,4,8),false,(113093/250000)⟩⟩,
   .regular ⟨.polynomial 0,[45, 26],⟨areaIndex (4,7,8),false,(24839/100000)⟩⟩, .regular ⟨.polynomial 23,[55, 9, 49],⟨areaIndex (2,8,9),true,(64719/200000)⟩⟩,
   .regular ⟨.polynomial 5,[73, 54, 71, 61, 19],⟨areaIndex (0,3,9),true,(280827/1000000)⟩⟩, .regular ⟨.polynomial 6,[47, 20, 73, 55, 72],⟨areaIndex (2,4,9),false,(9221/31250)⟩⟩,
   .regular ⟨.polynomial 24,[48, 6, 9, 56, 73],⟨areaIndex (4,7,9),false,(389019/1000000)⟩⟩, .regular ⟨.polynomial 25,[62, 31, 59, 11, 4],⟨areaIndex (2,3,7),true,(123779/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(123779/1000000)⟩, ⟨areaIndex (4,7,9),false,(389019/1000000)⟩, ⟨areaIndex (2,4,9),false,(9221/31250)⟩,
   ⟨areaIndex (0,3,9),true,(280827/1000000)⟩, ⟨areaIndex (2,8,9),true,(64719/200000)⟩, ⟨areaIndex (4,7,8),false,(24839/100000)⟩,
   ⟨areaIndex (3,4,8),false,(113093/250000)⟩, ⟨areaIndex (4,5,7),false,(302787/500000)⟩, ⟨areaIndex (3,4,7),false,(67283/200000)⟩,
   ⟨areaIndex (4,5,8),false,(431791/1000000)⟩, ⟨areaIndex (3,4,8),false,(56629/125000)⟩, ⟨areaIndex (0,4,7),true,(280779/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[65, 19, 4, 58, 2],⟨areaIndex (3,8,9),true,(87837/500000)⟩⟩, .regular ⟨.polynomial 27,[63, 4, 5, 76, 3, 23, 16],⟨areaIndex (0,2,3),true,(170909/500000)⟩⟩,
   .regular ⟨.polynomial 10,[62, 5, 56, 0, 6, 76, 24],⟨areaIndex (2,7,9),true,(188683/1000000)⟩⟩, .regular ⟨.polynomial 28,[59, 6, 57, 78, 22, 77, 4],⟨areaIndex (0,3,8),true,(57787/200000)⟩⟩,
   .regular ⟨.polynomial 29,[62, 39, 29, 78, 69, 15, 27],⟨areaIndex (0,7,9),true,(94649/500000)⟩⟩, .regular ⟨.polynomial 11,[80, 65, 74, 5, 1, 68, 11],⟨areaIndex (0,2,7),true,(227521/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[23, 64, 10, 81, 27, 29, 12],⟨areaIndex (0,2,9),true,(13351/62500)⟩⟩, .regular ⟨.polynomial 31,[83, 61, 69, 2, 76, 4, 8],⟨areaIndex (0,2,8),true,(346779/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[83, 12, 84, 7, 31, 29, 23],⟨areaIndex (0,2,3),true,(403111/1000000)⟩⟩, .regular ⟨.polynomial 33,[0, 63, 83, 13, 3, 8, 30],⟨areaIndex (2,3,7),true,(54293/250000)⟩⟩,
   .regular ⟨.polynomial 34,[85, 64, 21, 9, 84, 29, 31],⟨areaIndex (3,4,7),true,(10953/40000)⟩⟩, .regular ⟨.polynomial 34,[86, 65, 22, 10, 85, 30, 19],⟨areaIndex (0,8,9),true,(403103/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(403103/1000000)⟩, ⟨areaIndex (3,4,7),true,(10953/40000)⟩, ⟨areaIndex (2,3,7),true,(54293/250000)⟩,
   ⟨areaIndex (0,2,3),true,(403111/1000000)⟩, ⟨areaIndex (0,2,8),true,(346779/1000000)⟩, ⟨areaIndex (0,2,9),true,(13351/62500)⟩,
   ⟨areaIndex (0,2,7),true,(227521/1000000)⟩, ⟨areaIndex (0,7,9),true,(94649/500000)⟩, ⟨areaIndex (0,3,8),true,(57787/200000)⟩,
   ⟨areaIndex (2,7,9),true,(188683/1000000)⟩, ⟨areaIndex (0,2,3),true,(170909/500000)⟩, ⟨areaIndex (3,8,9),true,(87837/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[35, 2, 1],⟨areaIndex (2,4,7),true,(184997/1000000)⟩⟩, .regular ⟨.polynomial 36,[0, 73, 69],⟨areaIndex (2,4,8),true,(370997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[66, 0, 83, 6, 7, 64],⟨areaIndex (0,8,9),false,(394363/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(394363/1000000)⟩, ⟨areaIndex (2,4,8),true,(370997/1000000)⟩, ⟨areaIndex (2,4,7),true,(184997/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  exact false_of_endpoints (l := 3) (u := 0)
    (index := areaIndex (0,8,9)) (low := (403103/1000000))
    (high := (394363/1000000)) hb6
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmmpStage0
