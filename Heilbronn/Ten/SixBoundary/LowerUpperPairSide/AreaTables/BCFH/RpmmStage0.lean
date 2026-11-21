module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(837971/1000000)), ((21139/200000),(57397/100000)), ((53829/125000),(881577/1000000)), ((83193/200000),(907/1000)), ((53829/125000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21133/200000),(192827/250000)), ((119863/1000000),(667273/1000000)), ((21133/200000),(192827/250000)), ((35959/100000),(907/1000)), ((71/100),(1)), ((119863/1000000),(743661/1000000))]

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
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (3,5,7) true, Bracket.fact (0,3,8) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(71171/125000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(47039125221/62500000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(15460874779/62500000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (71171/125000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (47039125221/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (15460874779/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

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

def relation2 : Relation := .fan (0,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,3,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,2,3,4,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,3,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 3 2 4 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 7 0 3 4 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 7 8 0 2 3 4

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 7 8 0 3 4 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,2,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,4,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 8 0 3 4 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 4 7 0 2 3 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 4 8 0 2 3 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 7 8 0 2 3 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 7 8 0 2 4 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,2,3,4)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,2,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,3,4,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (0,2,4) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,4,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨0,2,3,4,9⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨0,3,4,7,9⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨3,2,4,7,9⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨7,0,2,8,9⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨8,3,4,7,9⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 0 3 4 7 8 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 0 7 2 3 4 9

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 0 8 2 3 4 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 0 8 2 3 4 9

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 0 9 2 3 4 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 0 9 2 4 7 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   clause21_holds S hs,
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 7],⟨areaIndex (3,7,8),false,(152777/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 26, 18],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 30, 14],⟨areaIndex (0,4,7),false,(566627/1000000)⟩⟩, .regular ⟨.polynomial 2,[7, 31, 29],⟨areaIndex (3,4,7),false,(380627/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[8, 29, 15],⟨areaIndex (0,3,8),false,(566627/1000000)⟩⟩, .regular ⟨.polynomial 4,[36, 31, 35, 33, 9],⟨areaIndex (0,2,7),true,(177457/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[38, 22, 36, 29, 7],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 6,[37, 21, 1, 24, 5],⟨areaIndex (2,4,7),true,(23303/200000)⟩⟩,
   .regular ⟨.polynomial 7,[39, 18, 37, 27, 8],⟨areaIndex (0,3,9),true,(153763/1000000)⟩⟩, .regular ⟨.polynomial 8,[38, 1, 35, 31, 14],⟨areaIndex (3,4,7),true,(129201/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[15, 6, 36, 32, 39],⟨areaIndex (2,4,7),false,(435897/1000000)⟩⟩, .regular ⟨.polynomial 9,[41, 21, 40, 27, 13],⟨areaIndex (2,3,4),true,(146663/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(146663/1000000)⟩, ⟨areaIndex (2,4,7),false,(435897/1000000)⟩, ⟨areaIndex (3,4,7),true,(129201/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(153763/1000000)⟩, ⟨areaIndex (2,4,7),true,(23303/200000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩,
   ⟨areaIndex (0,2,7),true,(177457/1000000)⟩, ⟨areaIndex (0,3,8),false,(566627/1000000)⟩, ⟨areaIndex (3,4,7),false,(380627/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(566627/1000000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩, ⟨areaIndex (3,7,8),false,(152777/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[41, 19, 37, 2, 9],⟨areaIndex (3,4,8),true,(135111/1000000)⟩⟩, .regular ⟨.polynomial 11,[7, 20, 39, 27, 2],⟨areaIndex (0,7,8),true,(48693/500000)⟩⟩,
   .regular ⟨.polynomial 12,[34, 21, 28, 1, 13],⟨areaIndex (2,4,8),true,(69429/500000)⟩⟩, .regular ⟨.polynomial 13,[8, 25, 39, 34, 18],⟨areaIndex (2,4,9),true,(93141/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[23, 47, 30, 45, 1, 44, 11],⟨areaIndex (2,4,7),true,(177297/1000000)⟩⟩, .regular ⟨.polynomial 15,[46, 30, 27, 11, 8, 0, 19],⟨areaIndex (2,3,7),true,(123057/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[23, 17, 6, 4, 47, 32, 25],⟨areaIndex (0,2,3),false,(600643/1000000)⟩⟩, .regular ⟨.polynomial 16,[50, 26, 7, 5, 48, 33, 24],⟨areaIndex (3,7,8),true,(115509/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[22, 19, 30, 6, 11, 27, 49],⟨areaIndex (7,8,9),false,(80049/500000)⟩⟩, .regular ⟨.polynomial 18,[26, 46, 6],⟨areaIndex (0,2,8),false,(649719/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[50, 8, 2],⟨areaIndex (0,3,8),true,(61179/200000)⟩⟩, .regular ⟨.polynomial 20,[48, 9, 30],⟨areaIndex (0,4,7),true,(141693/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(141693/500000)⟩, ⟨areaIndex (0,3,8),true,(61179/200000)⟩, ⟨areaIndex (0,2,8),false,(649719/1000000)⟩,
   ⟨areaIndex (7,8,9),false,(80049/500000)⟩, ⟨areaIndex (3,7,8),true,(115509/1000000)⟩, ⟨areaIndex (0,2,3),false,(600643/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(123057/1000000)⟩, ⟨areaIndex (2,4,7),true,(177297/1000000)⟩, ⟨areaIndex (2,4,9),true,(93141/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(69429/500000)⟩, ⟨areaIndex (0,7,8),true,(48693/500000)⟩, ⟨areaIndex (3,4,8),true,(135111/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 21,[12],⟨areaIndex (2,4,5),false,(853337/1000000)⟩⟩, .regular ⟨.polynomial 21,[43],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[31, 9, 2, 20, 31],⟨areaIndex (0,2,7),false,(210447/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[5, 41, 13, 21, 56, 15, 14],⟨areaIndex (3,4,7),true,(216841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,2, false⟩,[32, 0, 4, 56, 59, 58],⟨areaIndex (0,2,7),true,(178899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,4, false⟩,[33, 1, 5, 57, 33],⟨areaIndex (0,4,7),false,(221393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,4, true⟩,[34, 2, 6, 58, 35, 18],⟨areaIndex (2,4,7),false,(385481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[35, 3, 7, 59, 24, 50, 15],⟨areaIndex (2,7,9),true,(93401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,4,9, false⟩,[36, 4, 8, 60, 34, 42],⟨areaIndex (4,7,9),false,(202483/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[37, 20, 58, 10, 37],⟨areaIndex (3,4,8),false,(88433/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,2, true⟩,[4, 41, 20, 59, 39, 7],⟨areaIndex (0,2,8),false,(299829/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,4, false⟩,[5, 42, 21, 60, 64, 7],⟨areaIndex (3,4,8),true,(191307/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(191307/1000000)⟩, ⟨areaIndex (0,2,8),false,(299829/500000)⟩, ⟨areaIndex (3,4,8),false,(88433/250000)⟩,
   ⟨areaIndex (4,7,9),false,(202483/500000)⟩, ⟨areaIndex (2,7,9),true,(93401/1000000)⟩, ⟨areaIndex (2,4,7),false,(385481/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(221393/500000)⟩, ⟨areaIndex (0,2,7),true,(178899/1000000)⟩, ⟨areaIndex (3,4,7),true,(216841/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(210447/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(853337/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[11, 45, 51, 19, 11],⟨areaIndex (4,5,7),false,(1822/3125)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[0, 43, 44, 45, 25, 58, 19],⟨areaIndex (2,3,8),true,(173543/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[18, 45],⟨areaIndex (0,3,4),true,(715359/1000000)⟩⟩, .regular ⟨.polynomial 3,[43, 64, 3],⟨areaIndex (0,3,8),false,(2927/6250)⟩⟩,
   .regular ⟨.polynomial 5,[72, 24, 70, 63, 41],⟨areaIndex (0,2,9),true,(94349/1000000)⟩⟩, .regular ⟨.polynomial 22,[71, 60, 0, 29, 22],⟨areaIndex (2,4,9),true,(32623/250000)⟩⟩,
   .regular ⟨.polynomial 7,[73, 52, 3, 61, 16],⟨areaIndex (0,3,9),true,(58519/200000)⟩⟩, .regular ⟨.polynomial 9,[73, 53, 4, 1, 45],⟨areaIndex (2,3,4),true,(179393/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[46, 18, 5, 2, 74],⟨areaIndex (3,4,9),false,(63391/250000)⟩⟩, .regular ⟨.polynomial 10,[6, 52, 70, 17, 15],⟨areaIndex (3,4,8),true,(195793/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[17, 53, 22, 60, 15],⟨areaIndex (0,7,8),true,(111529/1000000)⟩⟩, .regular ⟨.polynomial 12,[9, 54, 61, 1, 46],⟨areaIndex (2,4,8),true,(112413/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(112413/500000)⟩, ⟨areaIndex (0,7,8),true,(111529/1000000)⟩, ⟨areaIndex (3,4,8),true,(195793/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(63391/250000)⟩, ⟨areaIndex (2,3,4),true,(179393/1000000)⟩, ⟨areaIndex (0,3,9),true,(58519/200000)⟩,
   ⟨areaIndex (2,4,9),true,(32623/250000)⟩, ⟨areaIndex (0,2,9),true,(94349/1000000)⟩, ⟨areaIndex (0,3,8),false,(2927/6250)⟩,
   ⟨areaIndex (0,3,4),true,(715359/1000000)⟩, ⟨areaIndex (2,3,8),true,(173543/1000000)⟩, ⟨areaIndex (4,5,7),false,(1822/3125)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 14,[55, 79, 62, 9, 0, 76, 8],⟨areaIndex (2,4,7),true,(58957/250000)⟩⟩, .regular ⟨.polynomial 15,[10, 17, 59, 20, 6, 0, 51],⟨areaIndex (2,3,7),true,(173217/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 64, 26, 12, 78, 2, 15],⟨areaIndex (3,4,7),true,(14239/62500)⟩⟩, .regular ⟨.polynomial 24,[70, 27, 8, 2, 10, 0, 18],⟨areaIndex (0,2,3),true,(288547/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[0, 59, 2, 77, 80, 4, 18],⟨areaIndex (0,2,7),true,(180511/1000000)⟩⟩, .regular ⟨.polynomial 16,[1, 60, 9, 6, 14, 67, 52],⟨areaIndex (0,2,4),true,(742067/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 61, 10, 7, 15, 68, 59],⟨areaIndex (3,7,8),true,(128599/1000000)⟩⟩, .regular ⟨.polynomial 26,[74, 8, 12, 69, 14, 0, 34],⟨areaIndex (0,2,3),true,(310539/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 9, 80, 70, 15, 63, 61],⟨areaIndex (7,8,9),true,(99673/1000000)⟩⟩, .regular ⟨.polynomial 17,[59, 56, 67, 10, 14, 64, 18],⟨areaIndex (7,8,9),false,(135431/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[63, 19, 32],⟨areaIndex (0,2,3),false,(236109/500000)⟩⟩, .regular ⟨.polynomial 18,[64, 84, 11],⟨areaIndex (0,2,8),false,(563751/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(563751/1000000)⟩, ⟨areaIndex (0,2,3),false,(236109/500000)⟩, ⟨areaIndex (7,8,9),false,(135431/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(99673/1000000)⟩, ⟨areaIndex (0,2,3),true,(310539/1000000)⟩, ⟨areaIndex (3,7,8),true,(128599/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(742067/1000000)⟩, ⟨areaIndex (0,2,7),true,(180511/1000000)⟩, ⟨areaIndex (0,2,3),true,(288547/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(14239/62500)⟩, ⟨areaIndex (2,3,7),true,(173217/1000000)⟩, ⟨areaIndex (2,4,7),true,(58957/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 29,[7, 13, 74],⟨areaIndex (0,2,8),true,(4813/12500)⟩⟩, .regular ⟨.polynomial 30,[22, 18, 16],⟨areaIndex (0,4,9),true,(75439/100000)⟩⟩,
   .regular ⟨.polynomial 30,[23, 64, 17],⟨areaIndex (0,3,9),false,(209171/500000)⟩⟩, .regular ⟨.polynomial 30,[24, 20, 65],⟨areaIndex (3,4,9),true,(127817/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[89, 17, 71],⟨areaIndex (0,4,7),true,(297529/1000000)⟩⟩, .regular ⟨.polynomial 21,[21],⟨areaIndex (2,4,5),false,(820607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[71, 17, 1, 13, 71],⟨areaIndex (0,2,7),false,(17411/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,9, true⟩,[72, 18, 2, 14, 26, 69],⟨areaIndex (0,7,9),false,(315809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[73, 19, 3, 15, 25, 87, 4],⟨areaIndex (3,7,9),true,(76761/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[74, 21, 94, 8, 30, 25],⟨areaIndex (3,4,8),true,(2517/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[75, 22, 95, 9, 97, 88],⟨areaIndex (4,5,8),true,(96929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[76, 23, 96, 10, 9, 29],⟨areaIndex (4,8,9),true,(41231/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(41231/200000)⟩, ⟨areaIndex (4,5,8),true,(96929/1000000)⟩, ⟨areaIndex (3,4,8),true,(2517/12500)⟩,
   ⟨areaIndex (3,7,9),true,(76761/500000)⟩, ⟨areaIndex (0,7,9),false,(315809/1000000)⟩, ⟨areaIndex (0,2,7),false,(17411/50000)⟩,
   ⟨areaIndex (2,4,5),false,(820607/1000000)⟩, ⟨areaIndex (0,4,7),true,(297529/1000000)⟩, ⟨areaIndex (3,4,9),true,(127817/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(209171/500000)⟩, ⟨areaIndex (0,4,9),true,(75439/100000)⟩, ⟨areaIndex (0,2,8),true,(4813/12500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[12, 86, 25, 19, 33, 28, 2],⟨areaIndex (3,4,7),true,(274843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[13, 87, 26, 20, 11, 31, 1],⟨areaIndex (4,7,9),true,(257641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,2, false⟩,[78, 1, 9, 102, 18, 20],⟨areaIndex (0,2,7),true,(214457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,4, false⟩,[79, 2, 10, 103, 79],⟨areaIndex (0,4,7),false,(24049/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[80, 3, 11, 104, 33, 14],⟨areaIndex (0,7,9),true,(104443/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[81, 4, 12, 105, 36, 96, 35],⟨areaIndex (2,7,9),true,(157/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,3,4, true⟩,[82, 5, 13, 106, 82],⟨areaIndex (3,4,7),false,(181049/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,4,9, false⟩,[83, 6, 14, 107, 81, 15],⟨areaIndex (4,7,9),false,(93229/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,2, true⟩,[4, 87, 33, 105, 85, 13],⟨areaIndex (0,2,8),false,(134899/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, true⟩,[5, 88, 34, 106, 83, 13],⟨areaIndex (0,8,9),false,(531019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,4, false⟩,[6, 89, 35, 107, 43, 9],⟨areaIndex (3,4,8),true,(9573/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[7, 90, 36, 108, 40, 19, 14],⟨areaIndex (3,8,9),true,(34771/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(34771/200000)⟩, ⟨areaIndex (3,4,8),true,(9573/40000)⟩, ⟨areaIndex (0,8,9),false,(531019/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(134899/250000)⟩, ⟨areaIndex (4,7,9),false,(93229/250000)⟩, ⟨areaIndex (3,4,7),false,(181049/500000)⟩,
   ⟨areaIndex (2,7,9),true,(157/1600)⟩, ⟨areaIndex (0,7,9),true,(104443/500000)⟩, ⟨areaIndex (0,4,7),false,(24049/62500)⟩,
   ⟨areaIndex (0,2,7),true,(214457/1000000)⟩, ⟨areaIndex (4,7,9),true,(257641/1000000)⟩, ⟨areaIndex (3,4,7),true,(274843/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,2,3, true⟩,[86, 10, 7, 19, 25, 58, 103],⟨areaIndex (2,3,7),false,(120849/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,4, true⟩,[87, 11, 8, 20, 90, 43],⟨areaIndex (2,4,7),false,(330221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[4, 29, 9, 39, 47, 3, 22],⟨areaIndex (3,4,7),true,(281963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[21, 96, 102, 38, 21],⟨areaIndex (4,5,7),false,(491779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[0, 94, 95, 17, 44, 109, 38],⟨areaIndex (2,3,8),true,(22029/100000)⟩⟩, .regular ⟨.polynomial 0,[34, 96],⟨areaIndex (0,3,4),true,(728449/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 25, 41],⟨areaIndex (0,2,4),true,(373907/500000)⟩⟩, .regular ⟨.polynomial 2,[95, 119, 4],⟨areaIndex (0,4,7),false,(5901/15625)⟩⟩,
   .regular ⟨.polynomial 3,[96, 117, 9],⟨areaIndex (0,3,8),false,(210151/500000)⟩⟩, .regular ⟨.polynomial 32,[28, 16, 19],⟨areaIndex (0,4,9),true,(95507/125000)⟩⟩,
   .regular ⟨.polynomial 4,[38, 29, 3, 122, 98],⟨areaIndex (0,2,7),true,(3362/15625)⟩⟩, .regular ⟨.polynomial 33,[4, 52, 54, 5, 97],⟨areaIndex (0,2,3),true,(326693/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(326693/1000000)⟩, ⟨areaIndex (0,2,7),true,(3362/15625)⟩, ⟨areaIndex (0,4,9),true,(95507/125000)⟩,
   ⟨areaIndex (0,3,8),false,(210151/500000)⟩, ⟨areaIndex (0,4,7),false,(5901/15625)⟩, ⟨areaIndex (0,2,4),true,(373907/500000)⟩,
   ⟨areaIndex (0,3,4),true,(728449/1000000)⟩, ⟨areaIndex (2,3,8),true,(22029/100000)⟩, ⟨areaIndex (4,5,7),false,(491779/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(281963/1000000)⟩, ⟨areaIndex (2,4,7),false,(330221/1000000)⟩, ⟨areaIndex (2,3,7),false,(120849/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 34,[124, 2, 53, 31, 100],⟨areaIndex (0,7,9),true,(210081/1000000)⟩⟩, .regular ⟨.polynomial 5,[129, 55, 6, 120, 98],⟨areaIndex (0,2,9),true,(26319/250000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 117, 0, 54, 39],⟨areaIndex (2,4,9),true,(18727/100000)⟩⟩, .regular ⟨.polynomial 7,[3, 35, 9, 118, 73],⟨areaIndex (0,3,9),true,(357851/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 36, 10, 119, 37],⟨areaIndex (2,3,4),true,(261753/1000000)⟩⟩, .regular ⟨.polynomial 35,[51, 37, 120, 14, 75],⟨areaIndex (3,7,9),true,(158047/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[12, 53, 37, 1, 107],⟨areaIndex (3,4,7),true,(56641/200000)⟩⟩, .regular ⟨.polynomial 9,[12, 39, 13, 4, 105],⟨areaIndex (2,3,4),true,(52719/200000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 111, 129, 1, 12],⟨areaIndex (3,4,8),true,(1557/6250)⟩⟩, .regular ⟨.polynomial 11,[10, 112, 40, 119, 19],⟨areaIndex (0,7,8),true,(14439/100000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 28, 9, 120, 48],⟨areaIndex (0,2,7),true,(124439/500000)⟩⟩, .regular ⟨.polynomial 37,[121, 5, 29, 52, 49],⟨areaIndex (2,3,7),true,(40341/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(40341/200000)⟩, ⟨areaIndex (0,2,7),true,(124439/500000)⟩, ⟨areaIndex (0,7,8),true,(14439/100000)⟩,
   ⟨areaIndex (3,4,8),true,(1557/6250)⟩, ⟨areaIndex (2,3,4),true,(52719/200000)⟩, ⟨areaIndex (3,4,7),true,(56641/200000)⟩,
   ⟨areaIndex (3,7,9),true,(158047/1000000)⟩, ⟨areaIndex (2,3,4),true,(261753/1000000)⟩, ⟨areaIndex (0,3,9),true,(357851/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(18727/100000)⟩, ⟨areaIndex (0,2,9),true,(26319/250000)⟩, ⟨areaIndex (0,7,9),true,(210081/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 37,[122, 6, 30, 53, 23],⟨areaIndex (7,8,9),true,(113021/1000000)⟩⟩, .regular ⟨.polynomial 12,[20, 116, 123, 4, 108],⟨areaIndex (2,4,8),true,(17859/62500)⟩⟩,
   .regular ⟨.polynomial 38,[5, 1, 26, 117, 109],⟨areaIndex (4,8,9),true,(72531/250000)⟩⟩, .regular ⟨.polynomial 13,[13, 47, 17, 130, 48],⟨areaIndex (2,4,9),true,(202019/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[119, 16, 126, 22, 2, 140, 19],⟨areaIndex (2,4,7),true,(296697/1000000)⟩⟩, .regular ⟨.polynomial 39,[120, 13, 4, 23, 2, 141, 33],⟨areaIndex (0,3,8),true,(382369/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[50, 7, 2, 142, 133, 49, 88],⟨areaIndex (0,7,9),true,(12789/50000)⟩⟩, .regular ⟨.polynomial 41,[11, 9, 2, 1, 7, 140, 34],⟨areaIndex (3,4,7),true,(39443/125000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 10, 3, 2, 8, 141, 37],⟨areaIndex (0,2,8),true,(235111/500000)⟩⟩, .regular ⟨.polynomial 42,[53, 0, 5, 3, 136, 142, 35],⟨areaIndex (2,3,4),true,(274937/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[33, 120, 0, 3, 2, 20, 18],⟨areaIndex (2,4,7),false,(305113/1000000)⟩⟩, .regular ⟨.polynomial 43,[1, 4, 3, 21, 6, 19, 34],⟨areaIndex (0,4,9),true,(867677/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(867677/1000000)⟩, ⟨areaIndex (2,4,7),false,(305113/1000000)⟩, ⟨areaIndex (2,3,4),true,(274937/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(235111/500000)⟩, ⟨areaIndex (3,4,7),true,(39443/125000)⟩, ⟨areaIndex (0,7,9),true,(12789/50000)⟩,
   ⟨areaIndex (0,3,8),true,(382369/1000000)⟩, ⟨areaIndex (2,4,7),true,(296697/1000000)⟩, ⟨areaIndex (2,4,9),true,(202019/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(72531/250000)⟩, ⟨areaIndex (2,4,8),true,(17859/62500)⟩, ⟨areaIndex (7,8,9),true,(113021/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 44,[127, 22, 134, 0, 10, 5, 38],⟨areaIndex (2,4,7),true,(154017/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(154017/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 2)
    (index := areaIndex (2,4,7)) (low := (154017/500000))
    (high := (305113/1000000)) hb11
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmmStage0
