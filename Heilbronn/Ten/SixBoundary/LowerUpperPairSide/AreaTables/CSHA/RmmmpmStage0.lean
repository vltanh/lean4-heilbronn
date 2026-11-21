module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((121299/1000000),(692393/1000000)), ((52917/500000),(589857/1000000)), ((93/250),(87253/100000)), ((41603/100000),(907/1000)), ((52917/500000),(87253/100000)), ((214453/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((158757/500000),(907/1000)), ((121299/1000000),(396223/500000)), ((52917/500000),(695331/1000000)), ((7721/62500),(34201/40000)), ((156737/200000),(1)), ((177419/1000000),(119149/157000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (1,3,8) true, Bracket.fact (2,4,7) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (1,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,9),false,(114544217/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,3,5),false,(495078719/500000000)⟩,
   ⟨areaIndex (1,2,5),false,(95837/125000)⟩, ⟨areaIndex (0,3,5),false,(878701/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,3),false,(87964404571/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(105327750317/250000000000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(12035595429/100000000000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (114544217/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (495078719/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (95837/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (878701/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (87964404571/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (105327750317/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (12035595429/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,2,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨7,0,2,3,4⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨7,2,5,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 8 2 3 5 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 5 8 0 2 3 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .affine (0,2,3,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,3,4,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,3,5,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def terms13 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms14 : SignedPoly := [((1),[(0,5,7),(0,3,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,3,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 5) (c := 4) (d := 3) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms15 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation17 : Relation := .fan (1,2,3) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (2,3,4) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 3 5 7 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,2,3,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,2,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (1,5,7) 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,5,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨5,0,1,2,7⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 26],⟨areaIndex (2,7,8),false,(55959/200000)⟩⟩, .regular ⟨.polynomial 1,[7, 33, 21],⟨areaIndex (0,2,7),false,(101529/200000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 22, 18],⟨areaIndex (3,5,7),false,(148351/250000)⟩⟩, .regular ⟨.polynomial 3,[39, 19, 38, 23, 4],⟨areaIndex (0,2,7),true,(209523/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[24, 18, 22, 20, 5],⟨areaIndex (2,7,9),true,(93731/1000000)⟩⟩, .regular ⟨.polynomial 5,[38, 25, 37, 26, 11],⟨areaIndex (3,5,7),true,(4599/20000)⟩⟩,
   .regular ⟨.polynomial 6,[38, 23, 35, 26, 4],⟨areaIndex (3,4,7),true,(6389/62500)⟩⟩, .regular ⟨.polynomial 7,[23, 14, 2, 15, 6],⟨areaIndex (5,7,9),true,(12389/100000)⟩⟩,
   .regular ⟨.polynomial 8,[29, 34, 24, 39, 28, 35, 5],⟨areaIndex (0,2,8),true,(83533/500000)⟩⟩, .regular ⟨.polynomial 9,[45, 17, 29, 36, 41, 24, 7],⟨areaIndex (3,5,8),true,(19529/100000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 6, 30],⟨areaIndex (0,3,7),false,(288561/500000)⟩⟩, .regular ⟨.polynomial 11,[31, 28, 4],⟨areaIndex (2,3,4),true,(9007/31250)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(9007/31250)⟩, ⟨areaIndex (0,3,7),false,(288561/500000)⟩, ⟨areaIndex (3,5,8),true,(19529/100000)⟩,
   ⟨areaIndex (0,2,8),true,(83533/500000)⟩, ⟨areaIndex (5,7,9),true,(12389/100000)⟩, ⟨areaIndex (3,4,7),true,(6389/62500)⟩,
   ⟨areaIndex (3,5,7),true,(4599/20000)⟩, ⟨areaIndex (2,7,9),true,(93731/1000000)⟩, ⟨areaIndex (0,2,7),true,(209523/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(148351/250000)⟩, ⟨areaIndex (0,2,7),false,(101529/200000)⟩, ⟨areaIndex (2,7,8),false,(55959/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[13, 32, 6],⟨areaIndex (2,5,7),false,(321227/500000)⟩⟩, .support 13 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [41, 0] ⟨areaIndex (0,2,5),true,(20757/200000)⟩,
   .support 14 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [42, 3] ⟨areaIndex (0,3,5),true,(121603/1000000)⟩, .regular ⟨.polynomial 15,[40],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 16,[28],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[23, 37, 49, 13, 54, 20, 19],⟨areaIndex (1,5,7),false,(160953/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[24, 38, 50, 14, 4, 1],⟨areaIndex (2,5,7),false,(512459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[25, 39, 51, 15, 53, 7],⟨areaIndex (3,4,7),true,(104141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[26, 40, 52, 16, 5, 41],⟨areaIndex (3,5,7),true,(9319/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[27, 40, 52, 12, 26, 21],⟨areaIndex (2,8,9),false,(575839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[5, 1, 38, 42, 58, 8],⟨areaIndex (0,2,7),true,(224121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[6, 2, 39, 43, 29, 8],⟨areaIndex (0,3,7),false,(126599/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(126599/250000)⟩, ⟨areaIndex (0,2,7),true,(224121/1000000)⟩, ⟨areaIndex (2,8,9),false,(575839/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(9319/40000)⟩, ⟨areaIndex (3,4,7),true,(104141/1000000)⟩, ⟨areaIndex (2,5,7),false,(512459/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(160953/200000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(121603/1000000)⟩, ⟨areaIndex (0,2,5),true,(20757/200000)⟩, ⟨areaIndex (2,5,7),false,(321227/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[7, 3, 40, 44, 49, 8],⟨areaIndex (1,2,7),true,(114429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[8, 4, 41, 45, 43, 39],⟨areaIndex (2,7,9),true,(99767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[9, 5, 42, 46, 9],⟨areaIndex (3,5,7),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[10, 17, 42, 46, 10],⟨areaIndex (2,3,8),false,(61871/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 36, 41, 43, 16, 40, 8],⟨areaIndex (3,4,8),true,(2609/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[10, 37, 42, 44, 43, 21],⟨areaIndex (5,8,9),true,(37107/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[8, 37, 4, 43, 18, 1, 41],⟨areaIndex (3,4,7),true,(131017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[9, 38, 5, 44, 45, 1],⟨areaIndex (5,7,9),true,(137799/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 55, 52],⟨areaIndex (1,2,3),true,(300429/1000000)⟩⟩, .regular ⟨.polynomial 18,[53, 50, 2],⟨areaIndex (2,3,4),true,(317017/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 50, 18, 54, 17],⟨areaIndex (1,2,7),true,(121021/1000000)⟩⟩, .regular ⟨.polynomial 20,[50, 3, 49, 43, 16],⟨areaIndex (5,8,9),true,(150953/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(150953/1000000)⟩, ⟨areaIndex (1,2,7),true,(121021/1000000)⟩, ⟨areaIndex (2,3,4),true,(317017/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(300429/1000000)⟩, ⟨areaIndex (5,7,9),true,(137799/1000000)⟩, ⟨areaIndex (3,4,7),true,(131017/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(37107/250000)⟩, ⟨areaIndex (3,4,8),true,(2609/20000)⟩, ⟨areaIndex (2,3,8),false,(61871/100000)⟩,
   ⟨areaIndex (3,5,7),false,(107/200)⟩, ⟨areaIndex (2,7,9),true,(99767/1000000)⟩, ⟨areaIndex (1,2,7),true,(114429/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 8,[57, 62, 52, 67, 56, 63, 9],⟨areaIndex (0,2,8),true,(23163/125000)⟩⟩, .regular ⟨.polynomial 21,[45, 55, 44, 58, 1, 57, 9],⟨areaIndex (5,7,9),true,(70493/500000)⟩⟩,
   .regular ⟨.polynomial 22,[44, 1, 69],⟨areaIndex (2,3,8),false,(601341/1000000)⟩⟩, .regular ⟨.polynomial 23,[4, 62, 59],⟨areaIndex (1,2,3),true,(307021/1000000)⟩⟩,
   .support 13 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [68, 21] ⟨areaIndex (0,2,5),true,(69619/500000)⟩, .support 14 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [69, 17] ⟨areaIndex (0,3,5),true,(35223/250000)⟩,
   .regular ⟨.polynomial 15,[2],⟨areaIndex (1,2,5),true,(307021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[49, 63, 75, 20, 2, 26],⟨areaIndex (2,5,7),false,(508711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[50, 64, 76, 21, 2, 65],⟨areaIndex (3,5,7),true,(117507/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[51, 64, 76, 8, 50, 45],⟨areaIndex (2,8,9),false,(11419/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[29, 1, 62, 66, 82, 5],⟨areaIndex (0,2,7),true,(56939/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[30, 2, 63, 67, 53, 5],⟨areaIndex (0,3,7),false,(252209/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(252209/500000)⟩, ⟨areaIndex (0,2,7),true,(56939/250000)⟩, ⟨areaIndex (2,8,9),false,(11419/20000)⟩,
   ⟨areaIndex (3,5,7),true,(117507/500000)⟩, ⟨areaIndex (2,5,7),false,(508711/1000000)⟩, ⟨areaIndex (1,2,5),true,(307021/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(35223/250000)⟩, ⟨areaIndex (0,2,5),true,(69619/500000)⟩, ⟨areaIndex (1,2,3),true,(307021/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(601341/1000000)⟩, ⟨areaIndex (5,7,9),true,(70493/500000)⟩, ⟨areaIndex (0,2,8),true,(23163/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[31, 3, 64, 68, 8, 5],⟨areaIndex (1,2,7),true,(62961/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[32, 39, 64, 68, 6, 73],⟨areaIndex (1,5,8),true,(21861/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[6, 58, 63, 65, 16, 62, 19],⟨areaIndex (3,4,8),true,(140903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[7, 59, 64, 66, 65, 13],⟨areaIndex (5,8,9),true,(152647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[6, 59, 26, 65, 18, 1, 63],⟨areaIndex (3,4,7),true,(137859/1000000)⟩⟩, .regular ⟨.polynomial 17,[4, 76, 73],⟨areaIndex (1,2,3),true,(155961/500000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 76, 62],⟨areaIndex (1,5,7),true,(59061/200000)⟩⟩, .regular ⟨.polynomial 18,[75, 72, 2],⟨areaIndex (2,3,4),true,(323859/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[2, 72, 13, 76, 39],⟨areaIndex (1,2,7),true,(12743/100000)⟩⟩, .regular ⟨.polynomial 25,[14, 65, 2, 72, 13],⟨areaIndex (1,5,8),true,(55057/500000)⟩⟩,
   .regular ⟨.polynomial 21,[66, 76, 65, 79, 6, 78, 19],⟨areaIndex (5,7,9),true,(3633/25000)⟩⟩, .regular ⟨.polynomial 23,[2, 82, 79],⟨areaIndex (1,2,3),true,(31343/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(31343/100000)⟩, ⟨areaIndex (5,7,9),true,(3633/25000)⟩, ⟨areaIndex (1,5,8),true,(55057/500000)⟩,
   ⟨areaIndex (1,2,7),true,(12743/100000)⟩, ⟨areaIndex (2,3,4),true,(323859/1000000)⟩, ⟨areaIndex (1,5,7),true,(59061/200000)⟩,
   ⟨areaIndex (1,2,3),true,(155961/500000)⟩, ⟨areaIndex (3,4,7),true,(137859/1000000)⟩, ⟨areaIndex (5,8,9),true,(152647/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(140903/1000000)⟩, ⟨areaIndex (1,5,8),true,(21861/200000)⟩, ⟨areaIndex (1,2,7),true,(62961/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 26,[2, 82, 68],⟨areaIndex (1,5,7),true,(148057/500000)⟩⟩, .support 13 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [89, 17] ⟨areaIndex (0,2,5),true,(7013/50000)⟩,
   .support 14 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [90, 14] ⟨areaIndex (0,3,5),true,(141431/1000000)⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (1,2,5),true,(31343/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[70, 84, 96, 17, 2, 47],⟨areaIndex (2,5,7),false,(508603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[71, 85, 97, 18, 2, 86],⟨areaIndex (3,5,7),true,(235071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[49, 0, 82, 86, 102, 4],⟨areaIndex (0,2,7),true,(227861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[50, 1, 83, 87, 73, 4],⟨areaIndex (0,3,7),false,(504363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[51, 2, 84, 88, 8, 4],⟨areaIndex (1,2,7),true,(128551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[4, 77, 82, 84, 5, 8],⟨areaIndex (1,5,8),true,(111457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 78, 83, 85, 14, 82, 17],⟨areaIndex (3,4,8),true,(17927/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[6, 79, 84, 86, 85, 12],⟨areaIndex (5,8,9),true,(2398/15625)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(2398/15625)⟩, ⟨areaIndex (3,4,8),true,(17927/125000)⟩, ⟨areaIndex (1,5,8),true,(111457/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(128551/1000000)⟩, ⟨areaIndex (0,3,7),false,(504363/1000000)⟩, ⟨areaIndex (0,2,7),true,(227861/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(235071/1000000)⟩, ⟨areaIndex (2,5,7),false,(508603/1000000)⟩, ⟨areaIndex (1,2,5),true,(31343/100000)⟩,
   ⟨areaIndex (0,3,5),true,(141431/1000000)⟩, ⟨areaIndex (0,2,5),true,(7013/50000)⟩, ⟨areaIndex (1,5,7),true,(148057/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[26, 79, 46, 85, 16, 1, 83],⟨areaIndex (3,4,7),true,(139413/1000000)⟩⟩, .regular ⟨.polynomial 17,[4, 96, 93],⟨areaIndex (1,2,3),true,(314551/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 96, 82],⟨areaIndex (1,5,7),true,(297457/1000000)⟩⟩, .regular ⟨.polynomial 18,[95, 92, 2],⟨areaIndex (2,3,4),true,(325413/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[2, 92, 12, 96, 59],⟨areaIndex (1,2,7),true,(2014/15625)⟩⟩, .regular ⟨.polynomial 27,[114, 93, 105, 13, 59],⟨areaIndex (0,2,5),true,(140903/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 86, 3, 93, 13],⟨areaIndex (1,5,8),true,(111703/1000000)⟩⟩, .regular ⟨.polynomial 21,[87, 97, 86, 100, 7, 99, 40],⟨areaIndex (5,7,9),true,(18181/125000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 103, 100],⟨areaIndex (1,2,3),true,(19681/62500)⟩⟩, .regular ⟨.polynomial 26,[2, 103, 89],⟨areaIndex (1,5,7),true,(297703/1000000)⟩⟩,
   .support 14 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [110, 14] ⟨areaIndex (0,3,5),true,(70723/500000)⟩, .regular ⟨.polynomial 15,[2],⟨areaIndex (1,2,5),true,(19681/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(19681/62500)⟩, ⟨areaIndex (0,3,5),true,(70723/500000)⟩, ⟨areaIndex (1,5,7),true,(297703/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(19681/62500)⟩, ⟨areaIndex (5,7,9),true,(18181/125000)⟩, ⟨areaIndex (1,5,8),true,(111703/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(140903/1000000)⟩, ⟨areaIndex (1,2,7),true,(2014/15625)⟩, ⟨areaIndex (2,3,4),true,(325413/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(297457/1000000)⟩, ⟨areaIndex (1,2,3),true,(314551/1000000)⟩, ⟨areaIndex (3,4,7),true,(139413/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[90, 104, 116, 17, 6, 67],⟨areaIndex (2,5,7),false,(101707/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[91, 105, 117, 18, 2, 106],⟨areaIndex (3,5,7),true,(3673/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[69, 0, 102, 106, 122, 8],⟨areaIndex (0,2,7),true,(227927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[70, 1, 103, 107, 93, 4],⟨areaIndex (0,3,7),false,(504361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[71, 2, 104, 108, 7, 4],⟨areaIndex (1,2,7),true,(2018/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[4, 97, 102, 104, 5, 7],⟨areaIndex (1,5,8),true,(112031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 98, 103, 105, 14, 102, 17],⟨areaIndex (3,4,8),true,(143991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[6, 99, 104, 106, 105, 11],⟨areaIndex (5,8,9),true,(38379/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[46, 99, 66, 105, 16, 1, 103],⟨areaIndex (3,4,7),true,(139767/1000000)⟩⟩, .regular ⟨.polynomial 17,[4, 116, 113],⟨areaIndex (1,2,3),true,(19697/62500)⟩⟩,
   .regular ⟨.polynomial 24,[4, 116, 102],⟨areaIndex (1,5,7),true,(298031/1000000)⟩⟩, .regular ⟨.polynomial 18,[115, 112, 2],⟨areaIndex (2,3,4),true,(325767/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(325767/1000000)⟩, ⟨areaIndex (1,5,7),true,(298031/1000000)⟩, ⟨areaIndex (1,2,3),true,(19697/62500)⟩,
   ⟨areaIndex (3,4,7),true,(139767/1000000)⟩, ⟨areaIndex (5,8,9),true,(38379/250000)⟩, ⟨areaIndex (3,4,8),true,(143991/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(112031/1000000)⟩, ⟨areaIndex (1,2,7),true,(2018/15625)⟩, ⟨areaIndex (0,3,7),false,(504361/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(227927/1000000)⟩, ⟨areaIndex (3,5,7),true,(3673/15625)⟩, ⟨areaIndex (2,5,7),false,(101707/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 19,[2, 112, 12, 116, 79],⟨areaIndex (1,2,7),true,(129231/1000000)⟩⟩, .regular ⟨.polynomial 27,[134, 113, 125, 13, 79],⟨areaIndex (0,2,5),true,(141411/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 106, 3, 113, 13],⟨areaIndex (1,5,8),true,(112091/1000000)⟩⟩, .regular ⟨.polynomial 21,[107, 117, 106, 120, 7, 119, 60],⟨areaIndex (5,7,9),true,(72727/500000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 123, 120],⟨areaIndex (1,2,3),true,(315231/1000000)⟩⟩, .regular ⟨.polynomial 26,[2, 123, 109],⟨areaIndex (1,5,7),true,(298091/1000000)⟩⟩,
   .support 14 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [130, 14] ⟨areaIndex (0,3,5),true,(141447/1000000)⟩, .regular ⟨.polynomial 15,[2],⟨areaIndex (1,2,5),true,(315231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[110, 124, 136, 17, 6, 87],⟨areaIndex (2,5,7),false,(508481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[111, 125, 137, 18, 2, 126],⟨areaIndex (3,5,7),true,(235073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[89, 0, 122, 126, 142, 8],⟨areaIndex (0,2,7),true,(227979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[90, 1, 123, 127, 6, 3],⟨areaIndex (1,2,7),true,(129289/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(129289/1000000)⟩, ⟨areaIndex (0,2,7),true,(227979/1000000)⟩, ⟨areaIndex (3,5,7),true,(235073/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(508481/1000000)⟩, ⟨areaIndex (1,2,5),true,(315231/1000000)⟩, ⟨areaIndex (0,3,5),true,(141447/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(298091/1000000)⟩, ⟨areaIndex (1,2,3),true,(315231/1000000)⟩, ⟨areaIndex (5,7,9),true,(72727/500000)⟩,
   ⟨areaIndex (1,5,8),true,(112091/1000000)⟩, ⟨areaIndex (0,2,5),true,(141411/1000000)⟩, ⟨areaIndex (1,2,7),true,(129231/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[3, 116, 121, 123, 4, 6],⟨areaIndex (1,5,8),true,(4487/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 117, 122, 124, 13, 121, 16],⟨areaIndex (3,4,8),true,(72063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[5, 118, 123, 125, 124, 10],⟨areaIndex (5,8,9),true,(76767/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[65, 118, 85, 124, 15, 1, 122],⟨areaIndex (3,4,7),true,(17481/125000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 135, 132],⟨areaIndex (1,2,3),true,(315289/1000000)⟩⟩, .regular ⟨.polynomial 24,[4, 135, 121],⟨areaIndex (1,5,7),true,(11927/40000)⟩⟩,
   .regular ⟨.polynomial 18,[134, 131, 2],⟨areaIndex (2,3,4),true,(40731/125000)⟩⟩, .regular ⟨.polynomial 19,[2, 131, 11, 135, 98],⟨areaIndex (1,2,7),true,(129307/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[153, 132, 144, 12, 98],⟨areaIndex (0,2,5),true,(141527/1000000)⟩⟩, .regular ⟨.polynomial 25,[13, 125, 3, 132, 12],⟨areaIndex (1,5,8),true,(11219/100000)⟩⟩,
   .regular ⟨.polynomial 21,[126, 136, 125, 139, 7, 138, 79],⟨areaIndex (5,7,9),true,(145457/1000000)⟩⟩, .regular ⟨.polynomial 23,[3, 142, 139],⟨areaIndex (1,2,3),true,(315307/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(315307/1000000)⟩, ⟨areaIndex (5,7,9),true,(145457/1000000)⟩, ⟨areaIndex (1,5,8),true,(11219/100000)⟩,
   ⟨areaIndex (0,2,5),true,(141527/1000000)⟩, ⟨areaIndex (1,2,7),true,(129307/1000000)⟩, ⟨areaIndex (2,3,4),true,(40731/125000)⟩,
   ⟨areaIndex (1,5,7),true,(11927/40000)⟩, ⟨areaIndex (1,2,3),true,(315289/1000000)⟩, ⟨areaIndex (3,4,7),true,(17481/125000)⟩,
   ⟨areaIndex (5,8,9),true,(76767/500000)⟩, ⟨areaIndex (3,4,8),true,(72063/500000)⟩, ⟨areaIndex (1,5,8),true,(4487/40000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 26,[2, 142, 128],⟨areaIndex (1,5,7),true,(29819/100000)⟩⟩, .regular ⟨.polynomial 15,[1],⟨areaIndex (1,2,5),true,(315307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[128, 142, 154, 15, 5, 105],⟨areaIndex (2,5,7),false,(508469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[106, 17, 139, 143, 159, 6],⟨areaIndex (0,2,7),true,(227991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[107, 18, 140, 144, 4, 2],⟨areaIndex (1,2,7),true,(129321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[2, 133, 138, 140, 3, 4],⟨areaIndex (1,5,8),true,(112209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 134, 139, 141, 11, 138, 14],⟨areaIndex (3,4,8),true,(36039/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[4, 135, 140, 142, 141, 8],⟨areaIndex (5,8,9),true,(76769/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[82, 135, 102, 141, 13, 1, 139],⟨areaIndex (3,4,7),true,(69933/500000)⟩⟩, .regular ⟨.polynomial 17,[4, 152, 149],⟨areaIndex (1,2,3),true,(315321/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 152, 138],⟨areaIndex (1,5,7),true,(298209/1000000)⟩⟩, .regular ⟨.polynomial 18,[151, 148, 2],⟨areaIndex (2,3,4),true,(162933/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(162933/500000)⟩, ⟨areaIndex (1,5,7),true,(298209/1000000)⟩, ⟨areaIndex (1,2,3),true,(315321/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(69933/500000)⟩, ⟨areaIndex (5,8,9),true,(76769/500000)⟩, ⟨areaIndex (3,4,8),true,(36039/250000)⟩,
   ⟨areaIndex (1,5,8),true,(112209/1000000)⟩, ⟨areaIndex (1,2,7),true,(129321/1000000)⟩, ⟨areaIndex (0,2,7),true,(227991/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(508469/1000000)⟩, ⟨areaIndex (1,2,5),true,(315307/1000000)⟩, ⟨areaIndex (1,5,7),true,(29819/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 19,[2, 148, 10, 152, 115],⟨areaIndex (1,2,7),true,(5173/40000)⟩⟩, .regular ⟨.polynomial 27,[170, 149, 161, 11, 115],⟨areaIndex (0,2,5),true,(141553/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 142, 3, 149, 11],⟨areaIndex (1,5,8),true,(112213/1000000)⟩⟩, .regular ⟨.polynomial 21,[143, 153, 142, 156, 7, 155, 96],⟨areaIndex (5,7,9),true,(72729/500000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 159, 156],⟨areaIndex (1,2,3),true,(12613/40000)⟩⟩, .regular ⟨.polynomial 26,[2, 159, 145],⟨areaIndex (1,5,7),true,(298213/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[1],⟨areaIndex (1,2,5),true,(12613/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[145, 159, 171, 15, 5, 122],⟨areaIndex (2,5,7),false,(254233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[123, 34, 156, 160, 176, 6],⟨areaIndex (0,2,7),true,(227993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[124, 35, 157, 161, 4, 2],⟨areaIndex (1,2,7),true,(8083/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[2, 150, 155, 157, 3, 4],⟨areaIndex (1,5,8),true,(112217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 151, 156, 158, 11, 155, 14],⟨areaIndex (3,4,8),true,(144163/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(144163/1000000)⟩, ⟨areaIndex (1,5,8),true,(112217/1000000)⟩, ⟨areaIndex (1,2,7),true,(8083/62500)⟩,
   ⟨areaIndex (0,2,7),true,(227993/1000000)⟩, ⟨areaIndex (2,5,7),false,(254233/500000)⟩, ⟨areaIndex (1,2,5),true,(12613/40000)⟩,
   ⟨areaIndex (1,5,7),true,(298213/1000000)⟩, ⟨areaIndex (1,2,3),true,(12613/40000)⟩, ⟨areaIndex (5,7,9),true,(72729/500000)⟩,
   ⟨areaIndex (1,5,8),true,(112213/1000000)⟩, ⟨areaIndex (0,2,5),true,(141553/1000000)⟩, ⟨areaIndex (1,2,7),true,(5173/40000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[4, 152, 157, 159, 158, 8],⟨areaIndex (5,8,9),true,(153539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[99, 152, 119, 158, 13, 1, 156],⟨areaIndex (3,4,7),true,(13987/100000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 169, 166],⟨areaIndex (1,2,3),true,(4927/15625)⟩⟩, .regular ⟨.polynomial 24,[4, 169, 155],⟨areaIndex (1,5,7),true,(298217/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[168, 165, 2],⟨areaIndex (2,3,4),true,(32587/100000)⟩⟩, .regular ⟨.polynomial 19,[2, 165, 10, 169, 132],⟨areaIndex (1,2,7),true,(129329/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[187, 166, 178, 11, 132],⟨areaIndex (0,2,5),true,(3539/25000)⟩⟩, .regular ⟨.polynomial 25,[12, 159, 3, 166, 11],⟨areaIndex (1,5,8),true,(56109/500000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 175, 172],⟨areaIndex (1,2,3),true,(315329/1000000)⟩⟩, .regular ⟨.polynomial 26,[1, 175, 161],⟨areaIndex (1,5,7),true,(149109/500000)⟩⟩,
   .regular ⟨.polynomial 15,[1],⟨areaIndex (1,2,5),true,(315329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[161, 175, 187, 14, 4, 138],⟨areaIndex (2,5,7),false,(101693/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(101693/200000)⟩, ⟨areaIndex (1,2,5),true,(315329/1000000)⟩, ⟨areaIndex (1,5,7),true,(149109/500000)⟩,
   ⟨areaIndex (1,2,3),true,(315329/1000000)⟩, ⟨areaIndex (1,5,8),true,(56109/500000)⟩, ⟨areaIndex (0,2,5),true,(3539/25000)⟩,
   ⟨areaIndex (1,2,7),true,(129329/1000000)⟩, ⟨areaIndex (2,3,4),true,(32587/100000)⟩, ⟨areaIndex (1,5,7),true,(298217/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(4927/15625)⟩, ⟨areaIndex (3,4,7),true,(13987/100000)⟩, ⟨areaIndex (5,8,9),true,(153539/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[68, 166, 182, 187, 194, 3, 6],⟨areaIndex (1,2,8),true,(70347/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[140, 51, 173, 177, 4, 2],⟨areaIndex (1,2,7),true,(12933/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[2, 166, 171, 173, 3, 4],⟨areaIndex (1,5,8),true,(112219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 167, 172, 174, 10, 171, 13],⟨areaIndex (3,4,8),true,(28833/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[114, 167, 134, 173, 11, 0, 171],⟨areaIndex (3,4,7),true,(139871/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 184, 181],⟨areaIndex (1,2,3),true,(31533/100000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 184, 170],⟨areaIndex (1,5,7),true,(298219/1000000)⟩⟩, .regular ⟨.polynomial 18,[183, 180, 2],⟨areaIndex (2,3,4),true,(325871/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 172, 1, 179, 8],⟨areaIndex (1,5,8),true,(5611/50000)⟩⟩, .regular ⟨.polynomial 26,[0, 187, 173],⟨areaIndex (1,5,7),true,(14911/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[120, 173, 140, 179, 2, 6, 177],⟨areaIndex (3,4,7),true,(4371/31250)⟩⟩, .regular ⟨.polynomial 18,[187, 184, 0],⟨areaIndex (2,3,4),true,(20367/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(20367/62500)⟩, ⟨areaIndex (3,4,7),true,(4371/31250)⟩, ⟨areaIndex (1,5,7),true,(14911/50000)⟩,
   ⟨areaIndex (1,5,8),true,(5611/50000)⟩, ⟨areaIndex (2,3,4),true,(325871/1000000)⟩, ⟨areaIndex (1,5,7),true,(298219/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(31533/100000)⟩, ⟨areaIndex (3,4,7),true,(139871/1000000)⟩, ⟨areaIndex (3,4,8),true,(28833/200000)⟩,
   ⟨areaIndex (1,5,8),true,(112219/1000000)⟩, ⟨areaIndex (1,2,7),true,(12933/100000)⟩, ⟨areaIndex (1,2,8),true,(70347/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,3,5),false,(878701/1000000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(31533/100000)⟩, ⟨areaIndex (1,2,7),true,(12933/100000)⟩, ⟨areaIndex (1,2,8),true,(70347/500000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(14911/50000)⟩, ⟨areaIndex (1,5,8),true,(5611/50000)⟩,
   ⟨areaIndex (2,3,4),true,(20367/62500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,7),true,(235073/1000000)⟩, ⟨areaIndex (3,5,8),true,(19529/100000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(72729/500000)⟩,
   ⟨areaIndex (5,8,9),true,(153539/1000000)⟩]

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
  have hsub : exported.all (state13.contains) = true := by decide +kernel
  intro e he
  exact hb14 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmmpmStage0
