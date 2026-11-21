module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rpmmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmmmppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(58137/200000)), ((21139/200000),(140411/250000)), ((106407/250000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(621621/1000000)), ((106987/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((170127/500000),(907/1000)), ((78403/250000),(875357/1000000)), ((144701/1000000),(672917/1000000)), ((444933/1000000),(907/1000)), ((788513/1000000),(1)), ((119863/1000000),(149017/200000))]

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
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (3,5,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (3,5,7) true, Bracket.fact (0,3,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(240104149/250000000)⟩, ⟨areaIndex (2,3,4),false,(864551231/1000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(31841731093/50000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(30736537757/125000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (240104149/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (864551231/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (31841731093/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (30736537757/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def terms1 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (0,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,4,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 3 2 4 5 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 4 8 0 3 5 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 7 8 0 2 3 5

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 8 0 3 4 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,4,7,8)

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (2,3,4,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,4,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (3,5,7,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation19 : Relation := .fan (0,3,5) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (0,4,7) 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .fan (2,3,4) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (3,5,7) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨7,3,4,5,8⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨8,0,3,4,7⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨8,3,4,5,7⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 4 3 5 7 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 5 8 0 3 4 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 7 8 0 3 4 5

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,3,5,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (3,4,5,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (4,5,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 9],⟨areaIndex (3,7,8),false,(248991/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 9],⟨areaIndex (0,7,8),false,(280287/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 30, 16],⟨areaIndex (0,5,7),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 3,[36, 27, 35, 28, 9],⟨areaIndex (1,2,5),true,(114929/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[35, 19, 34, 25, 5],⟨areaIndex (0,3,9),true,(6319/62500)⟩⟩, .regular ⟨.polynomial 5,[36, 19, 33, 28, 9],⟨areaIndex (2,3,7),true,(75639/500000)⟩⟩,
   .regular ⟨.polynomial 6,[36, 20, 34, 22, 10],⟨areaIndex (3,4,7),true,(114911/500000)⟩⟩, .regular ⟨.polynomial 7,[39, 30, 36, 3, 9],⟨areaIndex (0,2,5),true,(29147/200000)⟩⟩,
   .regular ⟨.polynomial 8,[30, 16, 25, 21, 7],⟨areaIndex (2,5,8),true,(2171/15625)⟩⟩, .regular ⟨.polynomial 9,[29, 37, 20, 40, 28, 38, 14],⟨areaIndex (2,5,7),true,(187423/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[39, 19, 24, 36, 38, 20, 7],⟨areaIndex (3,4,8),true,(1951/10000)⟩⟩, .regular ⟨.polynomial 11,[42, 19, 40, 28, 3, 23, 11],⟨areaIndex (0,7,8),true,(26281/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(26281/250000)⟩, ⟨areaIndex (3,4,8),true,(1951/10000)⟩, ⟨areaIndex (2,5,7),true,(187423/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(2171/15625)⟩, ⟨areaIndex (0,2,5),true,(29147/200000)⟩, ⟨areaIndex (3,4,7),true,(114911/500000)⟩,
   ⟨areaIndex (2,3,7),true,(75639/500000)⟩, ⟨areaIndex (0,3,9),true,(6319/62500)⟩, ⟨areaIndex (1,2,5),true,(114929/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(508137/1000000)⟩, ⟨areaIndex (0,7,8),false,(280287/1000000)⟩, ⟨areaIndex (3,7,8),false,(248991/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[42, 19, 27, 0, 7, 21, 15],⟨areaIndex (3,7,8),true,(47561/500000)⟩⟩, .regular ⟨.polynomial 13,[39, 1, 22],⟨areaIndex (0,4,7),true,(72781/250000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 33, 7],⟨areaIndex (2,3,4),true,(4741/10000)⟩⟩, .regular ⟨.polynomial 15,[33, 6, 25],⟨areaIndex (2,4,5),true,(20309/62500)⟩⟩,
   .regular ⟨.polynomial 16,[29, 3, 24],⟨areaIndex (3,5,7),true,(140561/500000)⟩⟩, .regular ⟨.polynomial 17,[40],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 18,[3],⟨areaIndex (2,4,5),false,(5259/10000)⟩⟩, .regular ⟨.polynomial 18,[3],⟨areaIndex (2,3,4),false,(42191/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,5, true⟩,[25, 13, 6, 48, 49, 47],⟨areaIndex (0,5,7),true,(15513/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,3,5, true⟩,[26, 14, 7, 49, 25, 37],⟨areaIndex (3,5,7),false,(235831/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[26, 5, 1, 50, 53, 45],⟨areaIndex (2,3,7),true,(151871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,3,4, false⟩,[27, 6, 2, 51, 53, 39],⟨areaIndex (3,4,7),true,(46299/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(46299/200000)⟩, ⟨areaIndex (2,3,7),true,(151871/1000000)⟩, ⟨areaIndex (3,5,7),false,(235831/500000)⟩,
   ⟨areaIndex (0,5,7),true,(15513/62500)⟩, ⟨areaIndex (2,3,4),false,(42191/62500)⟩, ⟨areaIndex (2,4,5),false,(5259/10000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (3,5,7),true,(140561/500000)⟩, ⟨areaIndex (2,4,5),true,(20309/62500)⟩,
   ⟨areaIndex (2,3,4),true,(4741/10000)⟩, ⟨areaIndex (0,4,7),true,(72781/250000)⟩, ⟨areaIndex (3,7,8),true,(47561/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[4, 0, 43, 1, 4],⟨areaIndex (3,4,7),false,(86037/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[5, 1, 44, 2, 6, 7],⟨areaIndex (4,5,7),false,(377291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 34, 13, 39, 49, 16],⟨areaIndex (2,5,8),true,(86897/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,3, false⟩,[1, 35, 36, 37, 57, 56, 55],⟨areaIndex (0,3,8),true,(77857/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,7, false⟩,[2, 36, 37, 38, 14, 7],⟨areaIndex (0,7,8),true,(66471/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[3, 37, 38, 39, 11, 4],⟨areaIndex (3,4,8),false,(293537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,7, true⟩,[4, 38, 39, 40, 6, 13],⟨areaIndex (3,7,8),true,(126357/1000000)⟩⟩, .regular ⟨.polynomial 0,[0, 40],⟨areaIndex (0,3,4),true,(726207/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 40],⟨areaIndex (0,3,5),true,(91599/125000)⟩⟩, .regular ⟨.polynomial 19,[37, 5, 46],⟨areaIndex (0,5,8),false,(99463/250000)⟩⟩,
   .regular ⟨.polynomial 20,[60, 5, 43],⟨areaIndex (0,4,7),true,(159471/500000)⟩⟩, .regular ⟨.polynomial 21,[12, 54, 11],⟨areaIndex (2,3,4),true,(238183/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(238183/500000)⟩, ⟨areaIndex (0,4,7),true,(159471/500000)⟩, ⟨areaIndex (0,5,8),false,(99463/250000)⟩,
   ⟨areaIndex (0,3,5),true,(91599/125000)⟩, ⟨areaIndex (0,3,4),true,(726207/1000000)⟩, ⟨areaIndex (3,7,8),true,(126357/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(293537/1000000)⟩, ⟨areaIndex (0,7,8),true,(66471/500000)⟩, ⟨areaIndex (0,3,8),true,(77857/200000)⟩,
   ⟨areaIndex (2,5,8),true,(86897/500000)⟩, ⟨areaIndex (4,5,7),false,(377291/1000000)⟩, ⟨areaIndex (3,4,7),false,(86037/200000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 22,[49, 5, 44],⟨areaIndex (3,5,7),true,(312357/1000000)⟩⟩, .regular ⟨.polynomial 5,[68, 0, 65, 60, 41],⟨areaIndex (2,3,7),true,(160597/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[6, 1, 66, 54, 42],⟨areaIndex (3,4,7),true,(133777/500000)⟩⟩, .regular ⟨.polynomial 23,[0, 47, 2, 48, 13],⟨areaIndex (3,7,8),true,(4467/31250)⟩⟩,
   .regular ⟨.polynomial 24,[12, 49, 66, 0, 10],⟨areaIndex (0,7,8),true,(168623/1000000)⟩⟩, .regular ⟨.polynomial 25,[30, 49, 54, 50, 40],⟨areaIndex (4,5,8),true,(107607/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 60, 50, 6, 55, 61, 23],⟨areaIndex (3,7,8),true,(155923/1000000)⟩⟩, .regular ⟨.polynomial 10,[10, 52, 6, 69, 71, 1, 13],⟨areaIndex (0,5,7),true,(182611/500000)⟩⟩,
   .regular ⟨.polynomial 27,[12, 52, 9, 57, 72, 2, 10],⟨areaIndex (3,4,7),true,(134731/500000)⟩⟩, .regular ⟨.polynomial 28,[13, 53, 12, 54, 27, 43, 44],⟨areaIndex (0,4,5),true,(40097/200000)⟩⟩,
   .regular ⟨.polynomial 29,[74, 2, 9],⟨areaIndex (0,3,5),true,(770579/1000000)⟩⟩, .regular ⟨.polynomial 29,[51, 75, 3],⟨areaIndex (3,5,7),false,(84383/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(84383/200000)⟩, ⟨areaIndex (0,3,5),true,(770579/1000000)⟩, ⟨areaIndex (0,4,5),true,(40097/200000)⟩,
   ⟨areaIndex (3,4,7),true,(134731/500000)⟩, ⟨areaIndex (0,5,7),true,(182611/500000)⟩, ⟨areaIndex (3,7,8),true,(155923/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(107607/1000000)⟩, ⟨areaIndex (0,7,8),true,(168623/1000000)⟩, ⟨areaIndex (3,7,8),true,(4467/31250)⟩,
   ⟨areaIndex (3,4,7),true,(133777/500000)⟩, ⟨areaIndex (2,3,7),true,(160597/1000000)⟩, ⟨areaIndex (3,5,7),true,(312357/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 13,[74, 7, 57],⟨areaIndex (0,4,7),true,(354623/1000000)⟩⟩, .regular ⟨.polynomial 14,[11, 68, 4],⟨areaIndex (2,3,4),true,(523059/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[68, 23, 8],⟨areaIndex (2,4,5),true,(374401/1000000)⟩⟩, .regular ⟨.polynomial 30,[6, 3, 62],⟨areaIndex (3,4,5),true,(126547/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[65, 9, 60],⟨areaIndex (3,5,7),true,(341923/1000000)⟩⟩, .regular ⟨.polynomial 31,[11, 62, 61],⟨areaIndex (4,5,7),true,(293607/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[4],⟨areaIndex (2,4,5),false,(476941/1000000)⟩⟩, .regular ⟨.polynomial 18,[4],⟨areaIndex (2,3,4),false,(625599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,3,5, true⟩,[61, 11, 7, 84, 60, 4],⟨areaIndex (3,5,7),false,(201073/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[61, 4, 13, 85, 62, 11],⟨areaIndex (0,4,7),false,(408199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,5, false⟩,[62, 5, 14, 86, 62],⟨areaIndex (0,5,7),false,(222607/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[63, 6, 15, 87, 90, 82],⟨areaIndex (2,3,7),true,(84429/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(84429/500000)⟩, ⟨areaIndex (0,5,7),false,(222607/500000)⟩, ⟨areaIndex (0,4,7),false,(408199/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(201073/500000)⟩, ⟨areaIndex (2,3,4),false,(625599/1000000)⟩, ⟨areaIndex (2,4,5),false,(476941/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(293607/1000000)⟩, ⟨areaIndex (3,5,7),true,(341923/1000000)⟩, ⟨areaIndex (3,4,5),true,(126547/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(374401/1000000)⟩, ⟨areaIndex (2,3,4),true,(523059/1000000)⟩, ⟨areaIndex (0,4,7),true,(354623/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,3,4, false⟩,[64, 7, 16, 88, 28, 8],⟨areaIndex (3,4,7),true,(147747/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,5, false⟩,[3, 70, 20, 87, 15, 7],⟨areaIndex (4,5,8),true,(112569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[6, 1, 81, 2, 7, 44],⟨areaIndex (4,5,7),false,(322797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[6, 71, 20, 76, 16, 19],⟨areaIndex (0,5,8),true,(32833/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,7, true⟩,[7, 72, 21, 77, 92, 5],⟨areaIndex (0,7,8),false,(54447/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,8),false,(54447/250000)⟩, ⟨areaIndex (0,5,8),true,(32833/125000)⟩, ⟨areaIndex (4,5,7),false,(322797/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(112569/1000000)⟩, ⟨areaIndex (3,4,7),true,(147747/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def zeroTest : BaryTest := ⟨(4,5,7), 8,0,8, false⟩

def zeroInputs : List Endpoint := [⟨areaIndex (4,5,7),false,(322797/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(112569/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(32833/125000)⟩,
   ⟨areaIndex (0,7,8),false,(54447/250000)⟩]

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
  have hsub : zeroInputs.all (state5.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb6 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-273667247/26899750000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmmmppStage0
