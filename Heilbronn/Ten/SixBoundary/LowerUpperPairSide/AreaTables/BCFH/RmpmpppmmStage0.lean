module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmpmpppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(714987/1000000)), ((21139/200000),(262867/500000)), ((117979/250000),(881577/1000000)), ((421691/1000000),(907/1000)), ((117979/250000),(881577/1000000)), ((114471/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((126173/500000),(732399/1000000)), ((146499/1000000),(38397/62500)), ((112497/1000000),(739731/1000000)), ((193113/500000),(448269/500000)), ((71/100),(1)), ((119863/1000000),(85591/125000))]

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
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,4),false,(132021/250000)⟩, ⟨areaIndex (1,4,9),false,(850408652277/1000000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(739872900289/1000000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,2,3),false,(884261244501/1000000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(347/500)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (132021/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (850408652277/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (739872900289/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (884261244501/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,3,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (1,3,5) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (2,4,5) 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,2,3,4,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨4,1,2,3,7⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨4,1,2,3,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨4,1,3,7,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨7,1,2,4,8⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 7 1 3 5 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 8 1 3 4 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 4 7 1 2 3 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 4 7 2 3 5 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 4 8 1 2 3 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 7 8 1 2 3 4

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,4,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (2,3,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 7],⟨areaIndex (3,7,8),false,(140023/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 23, 17],⟨areaIndex (1,2,8),false,(294941/500000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 28, 13],⟨areaIndex (1,4,7),false,(553873/1000000)⟩⟩, .regular ⟨.polynomial 2,[7, 29, 26],⟨areaIndex (3,4,7),false,(367873/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[8, 29, 26],⟨areaIndex (3,4,8),false,(367873/1000000)⟩⟩, .regular ⟨.polynomial 4,[8, 30, 13],⟨areaIndex (1,5,8),false,(618171/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[6, 23, 21],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 6,[38, 30, 37, 33, 11],⟨areaIndex (1,2,7),true,(122303/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[38, 32, 37, 36, 10],⟨areaIndex (1,2,3),true,(15179/100000)⟩⟩, .regular ⟨.polynomial 8,[42, 27, 41, 29, 15],⟨areaIndex (2,4,9),true,(55177/500000)⟩⟩,
   .regular ⟨.polynomial 9,[40, 23, 2, 26, 8],⟨areaIndex (2,4,7),true,(128697/1000000)⟩⟩, .regular ⟨.polynomial 10,[31, 26, 30, 0, 11],⟨areaIndex (2,3,7),true,(56903/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(56903/500000)⟩, ⟨areaIndex (2,4,7),true,(128697/1000000)⟩, ⟨areaIndex (2,4,9),true,(55177/500000)⟩,
   ⟨areaIndex (1,2,3),true,(15179/100000)⟩, ⟨areaIndex (1,2,7),true,(122303/1000000)⟩, ⟨areaIndex (4,5,7),false,(695577/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(618171/1000000)⟩, ⟨areaIndex (3,4,8),false,(367873/1000000)⟩, ⟨areaIndex (3,4,7),false,(367873/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(553873/1000000)⟩, ⟨areaIndex (1,2,8),false,(294941/500000)⟩, ⟨areaIndex (3,7,8),false,(140023/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[3, 22, 40, 30, 13],⟨areaIndex (1,3,9),true,(2979/20000)⟩⟩, .regular ⟨.polynomial 12,[4, 21, 38, 32, 16],⟨areaIndex (2,3,8),true,(52451/250000)⟩⟩,
   .regular ⟨.polynomial 13,[42, 23, 40, 26, 17],⟨areaIndex (3,4,7),true,(204283/1000000)⟩⟩, .regular ⟨.polynomial 14,[20, 11, 38, 35, 43],⟨areaIndex (2,4,7),false,(363669/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[46, 26, 44, 6, 18],⟨areaIndex (2,3,4),true,(2593/15625)⟩⟩, .regular ⟨.polynomial 16,[45, 24, 39, 2, 14],⟨areaIndex (3,4,8),true,(150829/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[20, 14, 41, 28, 46],⟨areaIndex (4,7,9),false,(206697/500000)⟩⟩, .regular ⟨.polynomial 18,[45, 32, 40, 7, 18],⟨areaIndex (1,2,7),true,(27471/200000)⟩⟩,
   .regular ⟨.polynomial 19,[0, 27, 43, 33, 4],⟨areaIndex (1,7,8),true,(106473/1000000)⟩⟩, .regular ⟨.polynomial 20,[9, 28, 34, 6, 20],⟨areaIndex (2,4,7),true,(211267/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 29, 35, 4, 21],⟨areaIndex (2,4,8),true,(239523/1000000)⟩⟩, .regular ⟨.polynomial 22,[50, 36, 31, 3, 48, 38, 17],⟨areaIndex (2,3,7),true,(83523/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(83523/500000)⟩, ⟨areaIndex (2,4,8),true,(239523/1000000)⟩, ⟨areaIndex (2,4,7),true,(211267/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(106473/1000000)⟩, ⟨areaIndex (1,2,7),true,(27471/200000)⟩, ⟨areaIndex (4,7,9),false,(206697/500000)⟩,
   ⟨areaIndex (3,4,8),true,(150829/1000000)⟩, ⟨areaIndex (2,3,4),true,(2593/15625)⟩, ⟨areaIndex (2,4,7),false,(363669/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(204283/1000000)⟩, ⟨areaIndex (2,3,8),true,(52451/250000)⟩, ⟨areaIndex (1,3,9),true,(2979/20000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[52, 37, 47, 10, 50, 1, 22],⟨areaIndex (3,4,7),true,(24641/100000)⟩⟩, .regular ⟨.polynomial 24,[43, 48, 12, 3, 54, 0, 6],⟨areaIndex (1,2,3),true,(194321/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[45, 33, 34, 4, 40, 1, 19],⟨areaIndex (2,3,8),true,(6871/31250)⟩⟩, .regular ⟨.polynomial 26,[1, 34, 3, 49, 53, 4, 22],⟨areaIndex (1,2,7),true,(151907/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[33, 27, 11, 7, 56, 41, 35],⟨areaIndex (1,2,3),false,(284193/1000000)⟩⟩, .regular ⟨.polynomial 27,[34, 28, 3, 36, 57, 42, 8],⟨areaIndex (2,3,4),false,(61113/250000)⟩⟩,
   .regular ⟨.polynomial 28,[52, 9, 37],⟨areaIndex (1,4,7),true,(292473/1000000)⟩⟩, .regular ⟨.polynomial 29,[4, 44, 30],⟨areaIndex (2,3,7),true,(172849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,2,3, true⟩,[37, 10, 1, 4, 3, 2],⟨areaIndex (2,3,7),false,(33857/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(33857/200000)⟩, ⟨areaIndex (2,3,7),true,(172849/1000000)⟩, ⟨areaIndex (1,4,7),true,(292473/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(61113/250000)⟩, ⟨areaIndex (1,2,3),false,(284193/1000000)⟩, ⟨areaIndex (1,2,7),true,(151907/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(6871/31250)⟩, ⟨areaIndex (1,2,3),true,(194321/1000000)⟩, ⟨areaIndex (3,4,7),true,(24641/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  have hb3 := replay_sound hs hx hr hb2 steps2_checked
  exact false_of_endpoints (l := 1) (u := 0)
    (index := areaIndex (2,3,7)) (low := (172849/1000000))
    (high := (33857/200000)) hb3
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpppmmStage0
