module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmppStage0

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
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(119993903/125000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩]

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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (119993903/125000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 2 7 1 3 5 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 3 5 2 4 7 8

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 7 8 2 3 4 5

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .affine (0,2,4,7)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,2,4,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (1,3,7,8)

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (2,3,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (3,5,7,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def terms14 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation18 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,3,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,3,5,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation23 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,3,5) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,2,3,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 28, 13],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 21, 8],⟨areaIndex (1,5,8),false,(618171/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 18, 14],⟨areaIndex (3,5,7),false,(12093/15625)⟩⟩, .regular ⟨.polynomial 3,[37, 13, 36, 16, 2],⟨areaIndex (2,4,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[30, 11, 24, 21, 6],⟨areaIndex (2,3,8),true,(204283/1000000)⟩⟩, .regular ⟨.polynomial 5,[30, 12, 27, 16, 6],⟨areaIndex (1,5,8),true,(210713/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[28, 16, 13, 30, 26, 18, 4],⟨areaIndex (2,3,7),true,(160373/1000000)⟩⟩, .regular ⟨.polynomial 7,[3, 14, 13, 24, 17, 16, 4],⟨areaIndex (2,4,8),true,(107211/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[26, 13, 17, 18, 25, 14, 8],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩, .regular ⟨.polynomial 9,[13, 42, 5],⟨areaIndex (0,4,7),false,(341677/500000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 38, 2],⟨areaIndex (0,2,8),false,(340683/500000)⟩⟩, .regular ⟨.polynomial 11,[32, 30, 2],⟨areaIndex (1,3,8),true,(56303/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(56303/200000)⟩, ⟨areaIndex (0,2,8),false,(340683/500000)⟩, ⟨areaIndex (0,4,7),false,(341677/500000)⟩,
   ⟨areaIndex (3,7,8),true,(19103/200000)⟩, ⟨areaIndex (2,4,8),true,(107211/1000000)⟩, ⟨areaIndex (2,3,7),true,(160373/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(210713/1000000)⟩, ⟨areaIndex (2,3,8),true,(204283/1000000)⟩, ⟨areaIndex (2,4,7),true,(105223/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(12093/15625)⟩, ⟨areaIndex (1,5,8),false,(618171/1000000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[13, 7, 19],⟨areaIndex (2,5,8),false,(662669/1000000)⟩⟩, .regular ⟨.polynomial 13,[20, 4, 18],⟨areaIndex (3,5,7),true,(56303/200000)⟩⟩,
   .support 14 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [37, 1] ⟨areaIndex (1,2,5),true,(3071/31250)⟩, .regular ⟨.polynomial 15,[24],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 15,[33],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 16,[31],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[7, 28, 45, 51, 52, 10],⟨areaIndex (2,4,7),true,(109357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,4, false⟩,[9, 25, 46, 47, 53, 0],⟨areaIndex (2,4,8),true,(109331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[22, 27, 14, 8, 22],⟨areaIndex (1,5,8),false,(76957/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[23, 28, 15, 9, 47, 38],⟨areaIndex (2,3,8),true,(41209/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[24, 29, 16, 10, 7, 6],⟨areaIndex (2,5,8),false,(554713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[7, 9, 35, 16, 7],⟨areaIndex (3,5,7),false,(653627/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(653627/1000000)⟩, ⟨areaIndex (2,5,8),false,(554713/1000000)⟩, ⟨areaIndex (2,3,8),true,(41209/200000)⟩,
   ⟨areaIndex (1,5,8),false,(76957/125000)⟩, ⟨areaIndex (2,4,8),true,(109331/1000000)⟩, ⟨areaIndex (2,4,7),true,(109357/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(3071/31250)⟩, ⟨areaIndex (3,5,7),true,(56303/200000)⟩, ⟨areaIndex (2,5,8),false,(662669/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[8, 10, 36, 17, 24, 7],⟨areaIndex (4,5,7),false,(333341/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[9, 32, 36, 3, 51, 27],⟨areaIndex (1,3,8),false,(574523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[10, 33, 37, 4, 11, 48],⟨areaIndex (1,5,8),true,(55889/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[11, 34, 38, 5, 11],⟨areaIndex (2,3,8),false,(107/200)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[12, 35, 39, 6, 42, 37],⟨areaIndex (4,5,8),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 34, 39, 41, 43, 9],⟨areaIndex (2,4,7),true,(134681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[5, 35, 36, 1, 44, 0],⟨areaIndex (2,4,8),true,(23393/200000)⟩⟩, .regular ⟨.polynomial 17,[41, 22],⟨areaIndex (2,3,5),true,(139073/200000)⟩⟩,
   .regular ⟨.polynomial 18,[46, 42, 1, 44, 9],⟨areaIndex (2,4,7),true,(135961/1000000)⟩⟩, .regular ⟨.polynomial 19,[65, 40, 62, 44, 5],⟨areaIndex (0,5,8),true,(48499/500000)⟩⟩,
   .regular ⟨.polynomial 6,[56, 44, 41, 58, 22, 46, 13],⟨areaIndex (2,3,7),true,(2522/15625)⟩⟩, .regular ⟨.polynomial 7,[2, 42, 41, 3, 45, 44, 11],⟨areaIndex (2,4,8),true,(26303/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(26303/200000)⟩, ⟨areaIndex (2,3,7),true,(2522/15625)⟩, ⟨areaIndex (0,5,8),true,(48499/500000)⟩,
   ⟨areaIndex (2,4,7),true,(135961/1000000)⟩, ⟨areaIndex (2,3,5),true,(139073/200000)⟩, ⟨areaIndex (2,4,8),true,(23393/200000)⟩,
   ⟨areaIndex (2,4,7),true,(134681/1000000)⟩, ⟨areaIndex (4,5,8),true,(99767/1000000)⟩, ⟨areaIndex (2,3,8),false,(107/200)⟩,
   ⟨areaIndex (1,5,8),true,(55889/250000)⟩, ⟨areaIndex (1,3,8),false,(574523/1000000)⟩, ⟨areaIndex (4,5,7),false,(333341/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 8,[54, 41, 45, 46, 4, 42, 36],⟨areaIndex (3,7,8),true,(95659/1000000)⟩⟩, .regular ⟨.polynomial 20,[66, 3, 44],⟨areaIndex (0,3,5),true,(141499/500000)⟩⟩,
   .regular ⟨.polynomial 11,[59, 57, 1],⟨areaIndex (1,3,8),true,(281659/1000000)⟩⟩, .regular ⟨.polynomial 21,[23, 4, 51],⟨areaIndex (3,5,7),false,(40787/62500)⟩⟩,
   .support 14 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [63, 17] ⟨areaIndex (1,2,5),true,(63857/500000)⟩, .support 22 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [64, 15] ⟨areaIndex (1,2,3),true,(122311/1000000)⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[44, 49, 15, 3, 44],⟨areaIndex (1,5,8),false,(76939/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[45, 50, 16, 4, 1, 11],⟨areaIndex (2,3,8),true,(209287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[46, 51, 17, 5, 3, 28],⟨areaIndex (2,5,8),false,(68977/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[29, 52, 56, 1, 3, 47],⟨areaIndex (1,3,8),false,(285759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[30, 53, 57, 2, 5, 68],⟨areaIndex (1,5,8),true,(113287/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 52, 57, 59, 61, 11],⟨areaIndex (2,4,7),true,(139127/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(139127/1000000)⟩, ⟨areaIndex (1,5,8),true,(113287/500000)⟩, ⟨areaIndex (1,3,8),false,(285759/500000)⟩,
   ⟨areaIndex (2,5,8),false,(68977/125000)⟩, ⟨areaIndex (2,3,8),true,(209287/1000000)⟩, ⟨areaIndex (1,5,8),false,(76939/125000)⟩,
   ⟨areaIndex (1,2,3),true,(122311/1000000)⟩, ⟨areaIndex (1,2,5),true,(63857/500000)⟩, ⟨areaIndex (3,5,7),false,(40787/62500)⟩,
   ⟨areaIndex (1,3,8),true,(281659/1000000)⟩, ⟨areaIndex (0,3,5),true,(141499/500000)⟩, ⟨areaIndex (3,7,8),true,(95659/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 17,[58, 11],⟨areaIndex (2,3,5),true,(695509/1000000)⟩⟩, .regular ⟨.polynomial 23,[84, 0, 11, 8, 51],⟨areaIndex (0,2,5),true,(50913/500000)⟩⟩,
   .regular ⟨.polynomial 24,[0, 57, 12, 61, 34],⟨areaIndex (0,5,8),true,(97493/1000000)⟩⟩, .regular ⟨.polynomial 6,[73, 61, 58, 75, 12, 63, 8],⟨areaIndex (2,3,7),true,(161467/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 59, 58, 3, 62, 61, 12],⟨areaIndex (2,4,8),true,(33049/250000)⟩⟩, .regular ⟨.polynomial 8,[71, 58, 62, 63, 4, 59, 53],⟨areaIndex (3,7,8),true,(47837/500000)⟩⟩,
   .regular ⟨.polynomial 20,[83, 3, 61],⟨areaIndex (0,3,5),true,(283493/1000000)⟩⟩, .regular ⟨.polynomial 11,[76, 74, 1],⟨areaIndex (1,3,8),true,(140837/500000)⟩⟩,
   .regular ⟨.polynomial 21,[40, 4, 68],⟨areaIndex (3,5,7),false,(652533/1000000)⟩⟩, .support 14 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [80, 12] ⟨areaIndex (1,2,5),true,(16063/125000)⟩,
   .support 22 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [81, 12] ⟨areaIndex (1,2,3),true,(123131/1000000)⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[61, 66, 12, 3, 61],⟨areaIndex (1,5,8),false,(615497/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(615497/1000000)⟩, ⟨areaIndex (1,2,3),true,(123131/1000000)⟩, ⟨areaIndex (1,2,5),true,(16063/125000)⟩,
   ⟨areaIndex (3,5,7),false,(652533/1000000)⟩, ⟨areaIndex (1,3,8),true,(140837/500000)⟩, ⟨areaIndex (0,3,5),true,(283493/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(47837/500000)⟩, ⟨areaIndex (2,4,8),true,(33049/250000)⟩, ⟨areaIndex (2,3,7),true,(161467/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(97493/1000000)⟩, ⟨areaIndex (0,2,5),true,(50913/500000)⟩, ⟨areaIndex (2,3,5),true,(695509/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[62, 67, 13, 4, 1, 11],⟨areaIndex (2,3,8),true,(26177/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[63, 68, 14, 5, 3, 45],⟨areaIndex (2,5,8),false,(34483/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[46, 69, 73, 1, 12, 7],⟨areaIndex (0,5,8),true,(19529/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[47, 70, 74, 2, 4, 65],⟨areaIndex (1,3,8),false,(285717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[48, 71, 75, 3, 6, 86],⟨areaIndex (1,5,8),true,(45331/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 70, 75, 77, 79, 12],⟨areaIndex (2,4,7),true,(2176/15625)⟩⟩,
   .regular ⟨.polynomial 17,[76, 12],⟨areaIndex (2,3,5),true,(173881/250000)⟩⟩, .regular ⟨.polynomial 25,[96, 4, 74],⟨areaIndex (0,3,5),true,(56729/200000)⟩⟩,
   .regular ⟨.polynomial 23,[103, 1, 0, 10, 70],⟨areaIndex (0,2,5),true,(102137/1000000)⟩⟩, .regular ⟨.polynomial 24,[0, 76, 1, 80, 53],⟨areaIndex (0,5,8),true,(24431/250000)⟩⟩,
   .regular ⟨.polynomial 6,[92, 80, 77, 94, 14, 82, 10],⟨areaIndex (2,3,7),true,(161473/1000000)⟩⟩, .regular ⟨.polynomial 7,[5, 78, 77, 4, 81, 80, 14],⟨areaIndex (2,4,8),true,(132229/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(132229/1000000)⟩, ⟨areaIndex (2,3,7),true,(161473/1000000)⟩, ⟨areaIndex (0,5,8),true,(24431/250000)⟩,
   ⟨areaIndex (0,2,5),true,(102137/1000000)⟩, ⟨areaIndex (0,3,5),true,(56729/200000)⟩, ⟨areaIndex (2,3,5),true,(173881/250000)⟩,
   ⟨areaIndex (2,4,7),true,(2176/15625)⟩, ⟨areaIndex (1,5,8),true,(45331/200000)⟩, ⟨areaIndex (1,3,8),false,(285717/500000)⟩,
   ⟨areaIndex (0,5,8),true,(19529/200000)⟩, ⟨areaIndex (2,5,8),false,(34483/62500)⟩, ⟨areaIndex (2,3,8),true,(26177/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 8,[90, 77, 81, 82, 5, 78, 72],⟨areaIndex (3,7,8),true,(23919/250000)⟩⟩, .regular ⟨.polynomial 26,[106, 103, 2],⟨areaIndex (0,2,3),true,(347473/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[103, 4, 81],⟨areaIndex (0,3,5),true,(70931/250000)⟩⟩, .regular ⟨.polynomial 11,[96, 94, 2],⟨areaIndex (1,3,8),true,(70419/250000)⟩⟩,
   .regular ⟨.polynomial 21,[60, 5, 88],⟨areaIndex (3,5,7),false,(652527/1000000)⟩⟩, .support 14 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [100, 15] ⟨areaIndex (1,2,5),true,(8033/62500)⟩,
   .support 22 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [101, 14] ⟨areaIndex (1,2,3),true,(61577/500000)⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[81, 86, 14, 3, 0, 12],⟨areaIndex (2,3,8),true,(13089/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[82, 87, 15, 4, 2, 64],⟨areaIndex (2,5,8),false,(137931/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[65, 88, 92, 1, 12, 6],⟨areaIndex (0,5,8),true,(24437/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[66, 89, 93, 2, 3, 84],⟨areaIndex (1,3,8),false,(571431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 88, 93, 95, 97, 11],⟨areaIndex (2,4,7),true,(139271/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(139271/1000000)⟩, ⟨areaIndex (1,3,8),false,(571431/1000000)⟩, ⟨areaIndex (0,5,8),true,(24437/250000)⟩,
   ⟨areaIndex (2,5,8),false,(137931/250000)⟩, ⟨areaIndex (2,3,8),true,(13089/62500)⟩, ⟨areaIndex (1,2,3),true,(61577/500000)⟩,
   ⟨areaIndex (1,2,5),true,(8033/62500)⟩, ⟨areaIndex (3,5,7),false,(652527/1000000)⟩, ⟨areaIndex (1,3,8),true,(70419/250000)⟩,
   ⟨areaIndex (0,3,5),true,(70931/250000)⟩, ⟨areaIndex (0,2,3),true,(347473/1000000)⟩, ⟨areaIndex (3,7,8),true,(23919/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 17,[94, 11],⟨areaIndex (2,3,5),true,(347763/500000)⟩⟩, .regular ⟨.polynomial 25,[114, 3, 92],⟨areaIndex (0,3,5),true,(70937/250000)⟩⟩,
   .regular ⟨.polynomial 27,[12, 94, 117, 101, 68],⟨areaIndex (0,3,9),true,(95199/500000)⟩⟩, .regular ⟨.polynomial 28,[2, 95, 102, 96, 69],⟨areaIndex (3,5,9),true,(4793/20000)⟩⟩,
   .regular ⟨.polynomial 23,[123, 3, 2, 10, 90],⟨areaIndex (0,2,5),true,(102157/1000000)⟩⟩, .regular ⟨.polynomial 24,[0, 96, 3, 100, 73],⟨areaIndex (0,5,8),true,(97757/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[6, 97, 96, 5, 100, 99, 13],⟨areaIndex (2,4,8),true,(16529/125000)⟩⟩, .regular ⟨.polynomial 20,[120, 1, 98],⟨areaIndex (0,3,5),true,(283757/1000000)⟩⟩,
   .support 14 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [115, 11] ⟨areaIndex (1,2,5),true,(128529/1000000)⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[77, 100, 104, 13, 4, 1],⟨areaIndex (0,5,8),true,(611/6250)⟩⟩,
   .regular ⟨.polynomial 25,[123, 0, 101],⟨areaIndex (0,3,5),true,(3547/12500)⟩⟩, .regular ⟨.polynomial 23,[130, 10, 0, 2, 97],⟨areaIndex (0,2,5),true,(102159/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(102159/1000000)⟩, ⟨areaIndex (0,3,5),true,(3547/12500)⟩, ⟨areaIndex (0,5,8),true,(611/6250)⟩,
   ⟨areaIndex (1,2,5),true,(128529/1000000)⟩, ⟨areaIndex (0,3,5),true,(283757/1000000)⟩, ⟨areaIndex (2,4,8),true,(16529/125000)⟩,
   ⟨areaIndex (0,5,8),true,(97757/1000000)⟩, ⟨areaIndex (0,2,5),true,(102157/1000000)⟩, ⟨areaIndex (3,5,9),true,(4793/20000)⟩,
   ⟨areaIndex (0,3,9),true,(95199/500000)⟩, ⟨areaIndex (0,3,5),true,(70937/250000)⟩, ⟨areaIndex (2,3,5),true,(347763/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 24,[0, 103, 1, 107, 80],⟨areaIndex (0,5,8),true,(97761/1000000)⟩⟩, .regular ⟨.polynomial 20,[126, 0, 104],⟨areaIndex (0,3,5),true,(283761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[15, 25, 117, 119, 133, 0, 1],⟨areaIndex (0,5,7),true,(124821/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(124821/1000000)⟩, ⟨areaIndex (0,3,5),true,(283761/1000000)⟩, ⟨areaIndex (0,5,8),true,(97761/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(283761/1000000)⟩, ⟨areaIndex (0,3,9),true,(95199/500000)⟩, ⟨areaIndex (0,5,7),true,(124821/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(97761/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(139271/1000000)⟩, ⟨areaIndex (2,4,8),true,(16529/125000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(4793/20000)⟩]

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
  have hsub : exported.all (state8.contains) = true := by decide +kernel
  intro e he
  exact hb9 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmppStage0
