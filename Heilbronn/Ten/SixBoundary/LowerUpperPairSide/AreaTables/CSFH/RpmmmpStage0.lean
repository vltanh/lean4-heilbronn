module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rpmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmmmpStage0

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
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (0,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (0,3,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (14375809/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,3,4,7,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 3 4 7 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 8 0 3 4 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 8 9 0 3 4 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,2,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,4,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,5,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,7,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (2,3,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .fan (0,2,4) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,3,5) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,8,9) 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (2,3,4) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,8,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨0,2,3,4,7⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,4,8,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (2,4,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 3 7 0 2 4 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,3,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 35, 18],⟨areaIndex (0,4,7),false,(662841/1000000)⟩⟩, .regular ⟨.polynomial 0,[5, 36, 32],⟨areaIndex (3,4,7),false,(476841/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[6, 32, 19],⟨areaIndex (0,3,8),false,(662841/1000000)⟩⟩, .regular ⟨.polynomial 2,[6, 33, 10],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[43, 34, 42, 38, 8],⟨areaIndex (0,2,8),true,(116903/1000000)⟩⟩, .regular ⟨.polynomial 4,[40, 34, 38, 36, 9],⟨areaIndex (0,7,9),true,(106603/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[45, 22, 42, 31, 7],⟨areaIndex (0,3,9),true,(49413/500000)⟩⟩, .regular ⟨.polynomial 6,[43, 21, 42, 24, 4],⟨areaIndex (3,4,7),true,(5521/50000)⟩⟩,
   .regular ⟨.polynomial 7,[44, 17, 38, 0, 7],⟨areaIndex (3,4,8),true,(3527/31250)⟩⟩, .regular ⟨.polynomial 8,[39, 17, 38, 18, 8],⟨areaIndex (4,8,9),true,(5521/50000)⟩⟩,
   .regular ⟨.polynomial 9,[45, 21, 41, 25, 8],⟨areaIndex (0,5,7),true,(27207/250000)⟩⟩, .regular ⟨.polynomial 10,[51, 32, 40, 38, 13],⟨areaIndex (0,2,9),true,(101183/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(101183/1000000)⟩, ⟨areaIndex (0,5,7),true,(27207/250000)⟩, ⟨areaIndex (4,8,9),true,(5521/50000)⟩,
   ⟨areaIndex (3,4,8),true,(3527/31250)⟩, ⟨areaIndex (3,4,7),true,(5521/50000)⟩, ⟨areaIndex (0,3,9),true,(49413/500000)⟩,
   ⟨areaIndex (0,7,9),true,(106603/1000000)⟩, ⟨areaIndex (0,2,8),true,(116903/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(662841/1000000)⟩, ⟨areaIndex (3,4,7),false,(476841/1000000)⟩, ⟨areaIndex (0,4,7),false,(662841/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[21, 5, 17, 48, 2, 47, 9],⟨areaIndex (4,7,9),true,(12673/100000)⟩⟩, .regular ⟨.polynomial 12,[49, 18, 29, 41, 6, 22, 16],⟨areaIndex (3,7,8),true,(93601/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[50, 19, 45, 26, 49, 4, 10],⟨areaIndex (3,4,7),true,(29031/200000)⟩⟩, .regular ⟨.polynomial 14,[10, 45, 37],⟨areaIndex (0,2,4),true,(302903/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[20, 51, 1],⟨areaIndex (0,4,7),false,(305343/500000)⟩⟩, .regular ⟨.polynomial 16,[21, 47, 8],⟨areaIndex (0,3,8),false,(642977/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[53, 7, 33],⟨areaIndex (0,3,5),true,(73707/250000)⟩⟩, .regular ⟨.polynomial 18,[47, 13, 24],⟨areaIndex (0,8,9),true,(292603/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[46, 43, 5],⟨areaIndex (2,3,4),true,(66231/200000)⟩⟩, .regular ⟨.polynomial 20,[0],⟨areaIndex (2,4,5),false,(133769/200000)⟩⟩,
   .regular ⟨.polynomial 20,[46],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,2, false⟩,[27, 8, 54, 58, 62, 7],⟨areaIndex (0,2,7),true,(108787/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(108787/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(133769/200000)⟩,
   ⟨areaIndex (2,3,4),true,(66231/200000)⟩, ⟨areaIndex (0,8,9),true,(292603/1000000)⟩, ⟨areaIndex (0,3,5),true,(73707/250000)⟩,
   ⟨areaIndex (0,3,8),false,(642977/1000000)⟩, ⟨areaIndex (0,4,7),false,(305343/500000)⟩, ⟨areaIndex (0,2,4),true,(302903/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(29031/200000)⟩, ⟨areaIndex (3,7,8),true,(93601/1000000)⟩, ⟨areaIndex (4,7,9),true,(12673/100000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[28, 9, 55, 59, 17, 53],⟨areaIndex (0,7,9),true,(108517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[7, 11, 53, 60, 13, 50, 44],⟨areaIndex (2,7,9),true,(60547/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,4, false⟩,[9, 35, 54, 56, 62, 11],⟨areaIndex (3,4,8),true,(127793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[10, 36, 55, 57, 56, 14],⟨areaIndex (4,8,9),true,(124987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[31, 0, 8, 58, 31],⟨areaIndex (0,8,9),false,(13243/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[0, 34, 4, 57, 65, 2, 45],⟨areaIndex (3,4,7),true,(183113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[7, 0, 53, 56, 67, 11, 62],⟨areaIndex (0,5,7),true,(119033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 1, 54, 57, 9, 31],⟨areaIndex (4,5,7),false,(571633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[0, 38, 41, 42, 16, 69, 8],⟨areaIndex (0,2,8),true,(129717/1000000)⟩⟩, .regular ⟨.polynomial 21,[0, 63, 55],⟨areaIndex (0,2,4),true,(315717/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[38, 69, 4],⟨areaIndex (0,4,7),false,(71591/125000)⟩⟩, .regular ⟨.polynomial 1,[39, 65, 8],⟨areaIndex (0,3,8),false,(39253/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(39253/62500)⟩, ⟨areaIndex (0,4,7),false,(71591/125000)⟩, ⟨areaIndex (0,2,4),true,(315717/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(129717/1000000)⟩, ⟨areaIndex (4,5,7),false,(571633/1000000)⟩, ⟨areaIndex (0,5,7),true,(119033/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(183113/1000000)⟩, ⟨areaIndex (0,8,9),false,(13243/20000)⟩, ⟨areaIndex (4,8,9),true,(124987/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(127793/1000000)⟩, ⟨areaIndex (2,7,9),true,(60547/500000)⟩, ⟨areaIndex (0,7,9),true,(108517/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 22,[71, 5, 51],⟨areaIndex (0,3,5),true,(305033/1000000)⟩⟩, .regular ⟨.polynomial 23,[65, 12, 42],⟨areaIndex (0,8,9),true,(294517/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[64, 61, 8],⟨areaIndex (2,3,4),true,(369113/1000000)⟩⟩, .regular ⟨.polynomial 25,[59, 13, 44],⟨areaIndex (2,8,9),true,(153547/500000)⟩⟩,
   .regular ⟨.polynomial 26,[79, 71, 6, 75, 44],⟨areaIndex (0,2,7),true,(110191/1000000)⟩⟩, .regular ⟨.polynomial 5,[80, 57, 77, 66, 18],⟨areaIndex (0,3,9),true,(59593/500000)⟩⟩,
   .regular ⟨.polynomial 7,[78, 51, 72, 12, 7],⟨areaIndex (3,4,8),true,(71213/500000)⟩⟩, .regular ⟨.polynomial 8,[73, 30, 72, 52, 8],⟨areaIndex (4,8,9),true,(13327/100000)⟩⟩,
   .regular ⟨.polynomial 11,[53, 2, 49, 80, 0, 79, 8],⟨areaIndex (4,7,9),true,(140149/1000000)⟩⟩, .regular ⟨.polynomial 12,[81, 50, 61, 73, 3, 54, 48],⟨areaIndex (3,7,8),true,(11969/125000)⟩⟩,
   .regular ⟨.polynomial 16,[50, 76, 3],⟨areaIndex (0,3,8),false,(122683/200000)⟩⟩, .regular ⟨.polynomial 27,[77, 50, 3],⟨areaIndex (0,8,9),false,(653867/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(653867/1000000)⟩, ⟨areaIndex (0,3,8),false,(122683/200000)⟩, ⟨areaIndex (3,7,8),true,(11969/125000)⟩,
   ⟨areaIndex (4,7,9),true,(140149/1000000)⟩, ⟨areaIndex (4,8,9),true,(13327/100000)⟩, ⟨areaIndex (3,4,8),true,(71213/500000)⟩,
   ⟨areaIndex (0,3,9),true,(59593/500000)⟩, ⟨areaIndex (0,2,7),true,(110191/1000000)⟩, ⟨areaIndex (2,8,9),true,(153547/500000)⟩,
   ⟨areaIndex (2,3,4),true,(369113/1000000)⟩, ⟨areaIndex (0,8,9),true,(294517/1000000)⟩, ⟨areaIndex (0,3,5),true,(305033/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.support 28 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [8, 0] ⟨areaIndex (0,2,9),true,(110809/1000000)⟩, .regular ⟨.polynomial 20,[10],⟨areaIndex (2,4,5),false,(630887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[54, 20, 81, 85, 8, 79],⟨areaIndex (0,7,9),true,(115209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[4, 5, 79, 86, 2, 76, 11],⟨areaIndex (2,7,9),true,(64119/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[17, 61, 80, 82, 81, 7],⟨areaIndex (4,8,9),true,(135449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[56, 0, 15, 83, 56],⟨areaIndex (0,8,9),false,(81461/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[0, 59, 3, 82, 90, 11, 70],⟨areaIndex (3,4,7),true,(11719/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[32, 0, 78, 81, 92, 18, 87],⟨areaIndex (0,5,7),true,(120349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[33, 1, 79, 82, 6, 56],⟨areaIndex (4,5,7),false,(135867/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[0, 63, 66, 67, 23, 94, 16],⟨areaIndex (0,2,8),true,(134053/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 67],⟨areaIndex (0,3,4),true,(347801/500000)⟩⟩, .regular ⟨.polynomial 21,[1, 89, 81],⟨areaIndex (0,2,4),true,(320053/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(320053/1000000)⟩, ⟨areaIndex (0,3,4),true,(347801/500000)⟩, ⟨areaIndex (0,2,8),true,(134053/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(135867/250000)⟩, ⟨areaIndex (0,5,7),true,(120349/1000000)⟩, ⟨areaIndex (3,4,7),true,(11719/62500)⟩,
   ⟨areaIndex (0,8,9),false,(81461/125000)⟩, ⟨areaIndex (4,8,9),true,(135449/1000000)⟩, ⟨areaIndex (2,7,9),true,(64119/500000)⟩,
   ⟨areaIndex (0,7,9),true,(115209/1000000)⟩, ⟨areaIndex (2,4,5),false,(630887/1000000)⟩, ⟨areaIndex (0,2,9),true,(110809/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 0,[64, 95, 5],⟨areaIndex (0,4,7),false,(568337/1000000)⟩⟩, .regular ⟨.polynomial 22,[96, 5, 76],⟨areaIndex (0,3,5),true,(306349/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[90, 11, 67],⟨areaIndex (0,8,9),true,(301209/1000000)⟩⟩, .regular ⟨.polynomial 30,[86, 11, 18],⟨areaIndex (2,4,9),true,(361387/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[84, 12, 69],⟨areaIndex (2,8,9),true,(157119/500000)⟩⟩, .regular ⟨.polynomial 26,[104, 96, 5, 100, 69],⟨areaIndex (0,2,7),true,(55333/500000)⟩⟩,
   .regular ⟨.polynomial 5,[105, 82, 7, 91, 43],⟨areaIndex (0,3,9),true,(3731/31250)⟩⟩, .regular ⟨.polynomial 7,[8, 76, 97, 12, 6],⟨areaIndex (3,4,8),true,(144507/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[98, 23, 97, 77, 7],⟨areaIndex (4,8,9),true,(8531/62500)⟩⟩, .regular ⟨.polynomial 11,[78, 2, 74, 10, 0, 104, 22],⟨areaIndex (4,7,9),true,(28851/200000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 83, 6, 105, 21, 15, 73],⟨areaIndex (2,3,7),true,(95611/1000000)⟩⟩, .regular ⟨.polynomial 12,[12, 76, 87, 99, 4, 80, 74],⟨areaIndex (3,7,8),true,(95943/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(95943/1000000)⟩, ⟨areaIndex (2,3,7),true,(95611/1000000)⟩, ⟨areaIndex (4,7,9),true,(28851/200000)⟩,
   ⟨areaIndex (4,8,9),true,(8531/62500)⟩, ⟨areaIndex (3,4,8),true,(144507/1000000)⟩, ⟨areaIndex (0,3,9),true,(3731/31250)⟩,
   ⟨areaIndex (0,2,7),true,(55333/500000)⟩, ⟨areaIndex (2,8,9),true,(157119/500000)⟩, ⟨areaIndex (2,4,9),true,(361387/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(301209/1000000)⟩, ⟨areaIndex (0,3,5),true,(306349/1000000)⟩, ⟨areaIndex (0,4,7),false,(568337/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 16,[76, 102, 4],⟨areaIndex (0,3,8),false,(305667/500000)⟩⟩, .regular ⟨.polynomial 27,[103, 76, 4],⟨areaIndex (0,8,9),false,(650641/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[3, 97, 19],⟨areaIndex (2,3,4),true,(75223/200000)⟩⟩, .support 28 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [10, 1] ⟨areaIndex (0,2,9),true,(57189/500000)⟩,
   .regular ⟨.polynomial 20,[1],⟨areaIndex (2,4,5),false,(124777/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[81, 22, 108, 112, 10, 106],⟨areaIndex (0,7,9),true,(115277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[5, 6, 106, 113, 2, 103, 13],⟨areaIndex (2,7,9),true,(130011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[18, 88, 107, 109, 108, 9],⟨areaIndex (4,8,9),true,(8573/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[83, 0, 17, 110, 83],⟨areaIndex (0,8,9),false,(649969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[0, 86, 3, 109, 22, 13, 97],⟨areaIndex (3,4,7),true,(188357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[59, 0, 105, 11, 119, 20, 114],⟨areaIndex (0,5,7),true,(120519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[60, 1, 106, 12, 6, 83],⟨areaIndex (4,5,7),false,(536013/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(536013/1000000)⟩, ⟨areaIndex (0,5,7),true,(120519/1000000)⟩, ⟨areaIndex (3,4,7),true,(188357/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(649969/1000000)⟩, ⟨areaIndex (4,8,9),true,(8573/62500)⟩, ⟨areaIndex (2,7,9),true,(130011/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(115277/1000000)⟩, ⟨areaIndex (2,4,5),false,(124777/200000)⟩, ⟨areaIndex (0,2,9),true,(57189/500000)⟩,
   ⟨areaIndex (2,3,4),true,(75223/200000)⟩, ⟨areaIndex (0,8,9),false,(650641/1000000)⟩, ⟨areaIndex (0,3,8),false,(305667/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[0, 90, 93, 94, 24, 121, 18],⟨areaIndex (0,2,8),true,(135459/1000000)⟩⟩, .regular ⟨.polynomial 29,[13, 94],⟨areaIndex (0,3,4),true,(695793/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 116, 108],⟨areaIndex (0,2,4),true,(321459/1000000)⟩⟩, .regular ⟨.polynomial 0,[91, 122, 5],⟨areaIndex (0,4,7),false,(141871/250000)⟩⟩,
   .regular ⟨.polynomial 22,[123, 5, 103],⟨areaIndex (0,3,5),true,(306519/1000000)⟩⟩, .regular ⟨.polynomial 23,[117, 11, 94],⟨areaIndex (0,8,9),true,(301277/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[113, 11, 20],⟨areaIndex (2,4,9),true,(183633/500000)⟩⟩, .regular ⟨.polynomial 25,[111, 12, 96],⟨areaIndex (2,8,9),true,(316011/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[131, 123, 5, 127, 96],⟨areaIndex (0,2,7),true,(5541/50000)⟩⟩, .regular ⟨.polynomial 5,[132, 109, 7, 118, 70],⟨areaIndex (0,3,9),true,(119417/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 103, 124, 12, 6],⟨areaIndex (3,4,8),true,(28979/200000)⟩⟩, .regular ⟨.polynomial 8,[125, 25, 124, 104, 7],⟨areaIndex (4,8,9),true,(68687/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(68687/500000)⟩, ⟨areaIndex (3,4,8),true,(28979/200000)⟩, ⟨areaIndex (0,3,9),true,(119417/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(5541/50000)⟩, ⟨areaIndex (2,8,9),true,(316011/1000000)⟩, ⟨areaIndex (2,4,9),true,(183633/500000)⟩,
   ⟨areaIndex (0,8,9),true,(301277/1000000)⟩, ⟨areaIndex (0,3,5),true,(306519/1000000)⟩, ⟨areaIndex (0,4,7),false,(141871/250000)⟩,
   ⟨areaIndex (0,2,4),true,(321459/1000000)⟩, ⟨areaIndex (0,3,4),true,(695793/1000000)⟩, ⟨areaIndex (0,2,8),true,(135459/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 11,[105, 2, 101, 10, 0, 131, 23],⟨areaIndex (4,7,9),true,(144913/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 110, 6, 132, 21, 15, 100],⟨areaIndex (2,3,7),true,(24313/250000)⟩⟩,
   .regular ⟨.polynomial 12,[12, 103, 114, 126, 4, 107, 101],⟨areaIndex (3,7,8),true,(47983/500000)⟩⟩, .regular ⟨.polynomial 16,[103, 129, 4],⟨areaIndex (0,3,8),false,(305473/500000)⟩⟩,
   .regular ⟨.polynomial 27,[130, 103, 4],⟨areaIndex (0,8,9),false,(649763/1000000)⟩⟩, .regular ⟨.polynomial 19,[3, 124, 19],⟨areaIndex (2,3,4),true,(378609/1000000)⟩⟩,
   .support 28 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [10, 1] ⟨areaIndex (0,2,9),true,(23059/200000)⟩, .regular ⟨.polynomial 20,[1],⟨areaIndex (2,4,5),false,(621391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[108, 22, 135, 139, 10, 133],⟨areaIndex (0,7,9),true,(23057/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[5, 6, 133, 140, 2, 130, 13],⟨areaIndex (2,7,9),true,(130449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[18, 115, 134, 136, 135, 9],⟨areaIndex (4,8,9),true,(68741/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[110, 0, 17, 137, 110],⟨areaIndex (0,8,9),false,(129931/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(129931/200000)⟩, ⟨areaIndex (4,8,9),true,(68741/500000)⟩, ⟨areaIndex (2,7,9),true,(130449/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(23057/200000)⟩, ⟨areaIndex (2,4,5),false,(621391/1000000)⟩, ⟨areaIndex (0,2,9),true,(23059/200000)⟩,
   ⟨areaIndex (2,3,4),true,(378609/1000000)⟩, ⟨areaIndex (0,8,9),false,(649763/1000000)⟩, ⟨areaIndex (0,3,8),false,(305473/500000)⟩,
   ⟨areaIndex (3,7,8),true,(47983/500000)⟩, ⟨areaIndex (2,3,7),true,(24313/250000)⟩, ⟨areaIndex (4,7,9),true,(144913/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[0, 113, 3, 136, 22, 13, 124],⟨areaIndex (3,4,7),true,(377/2000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[86, 0, 132, 11, 146, 20, 141],⟨areaIndex (0,5,7),true,(120541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[87, 1, 133, 12, 6, 110],⟨areaIndex (4,5,7),false,(532757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[0, 117, 120, 121, 24, 148, 18],⟨areaIndex (0,2,8),true,(135991/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[13, 121],⟨areaIndex (0,3,4),true,(86977/125000)⟩⟩, .regular ⟨.polynomial 21,[1, 143, 135],⟨areaIndex (0,2,4),true,(321991/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[118, 149, 5],⟨areaIndex (0,4,7),false,(567341/1000000)⟩⟩, .regular ⟨.polynomial 22,[150, 5, 130],⟨areaIndex (0,3,5),true,(306541/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[144, 11, 121],⟨areaIndex (0,8,9),true,(60257/200000)⟩⟩, .regular ⟨.polynomial 30,[140, 11, 20],⟨areaIndex (2,4,9),true,(184181/500000)⟩⟩,
   .regular ⟨.polynomial 5,[157, 134, 5, 143, 95],⟨areaIndex (0,3,9),true,(5971/50000)⟩⟩, .regular ⟨.polynomial 7,[6, 128, 149, 10, 4],⟨areaIndex (3,4,8),true,(144959/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(144959/1000000)⟩, ⟨areaIndex (0,3,9),true,(5971/50000)⟩, ⟨areaIndex (2,4,9),true,(184181/500000)⟩,
   ⟨areaIndex (0,8,9),true,(60257/200000)⟩, ⟨areaIndex (0,3,5),true,(306541/1000000)⟩, ⟨areaIndex (0,4,7),false,(567341/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(321991/1000000)⟩, ⟨areaIndex (0,3,4),true,(86977/125000)⟩, ⟨areaIndex (0,2,8),true,(135991/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(532757/1000000)⟩, ⟨areaIndex (0,5,7),true,(120541/1000000)⟩, ⟨areaIndex (3,4,7),true,(377/2000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 8,[150, 23, 149, 129, 5],⟨areaIndex (4,8,9),true,(34379/250000)⟩⟩, .regular ⟨.polynomial 11,[130, 2, 126, 8, 0, 156, 21],⟨areaIndex (4,7,9),true,(14503/100000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 135, 4, 157, 19, 13, 125],⟨areaIndex (2,3,7),true,(97639/1000000)⟩⟩, .regular ⟨.polynomial 12,[10, 128, 139, 151, 4, 132, 126],⟨areaIndex (3,7,8),true,(95969/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[159, 152, 0],⟨areaIndex (0,3,8),true,(281969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[129, 16, 156, 160, 6, 154],⟨areaIndex (0,7,9),true,(57643/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[11, 135, 154, 156, 155, 4],⟨areaIndex (4,8,9),true,(27507/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[130, 0, 10, 157, 130],⟨areaIndex (0,8,9),false,(324801/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[0, 133, 2, 156, 15, 8, 144],⟨areaIndex (3,4,7),true,(188523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[106, 0, 152, 6, 166, 13, 161],⟨areaIndex (0,5,7),true,(3767/31250)⟩⟩,
   .regular ⟨.polynomial 29,[6, 139],⟨areaIndex (0,3,4),true,(695819/1000000)⟩⟩, .regular ⟨.polynomial 22,[166, 1, 146],⟨areaIndex (0,3,5),true,(19159/62500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(19159/62500)⟩, ⟨areaIndex (0,3,4),true,(695819/1000000)⟩, ⟨areaIndex (0,5,7),true,(3767/31250)⟩,
   ⟨areaIndex (3,4,7),true,(188523/1000000)⟩, ⟨areaIndex (0,8,9),false,(324801/500000)⟩, ⟨areaIndex (4,8,9),true,(27507/200000)⟩,
   ⟨areaIndex (0,7,9),true,(57643/500000)⟩, ⟨areaIndex (0,3,8),true,(281969/1000000)⟩, ⟨areaIndex (3,7,8),true,(95969/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(97639/1000000)⟩, ⟨areaIndex (4,7,9),true,(14503/100000)⟩, ⟨areaIndex (4,8,9),true,(34379/250000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 23,[160, 6, 137],⟨areaIndex (0,8,9),true,(150643/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(150643/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(695819/1000000)⟩, ⟨areaIndex (0,3,5),true,(19159/62500)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(281969/1000000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,5,7),true,(3767/31250)⟩,
   ⟨areaIndex (0,8,9),true,(150643/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩]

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
  have hsub : exported.all (state11.contains) = true := by decide +kernel
  intro e he
  exact hb12 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmmmpStage0
