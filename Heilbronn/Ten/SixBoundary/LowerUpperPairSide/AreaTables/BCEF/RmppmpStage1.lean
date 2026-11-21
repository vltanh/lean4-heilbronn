module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmppmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmppmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(15701/25000)), ((21139/200000),(292987/1000000)), ((437679/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(292987/1000000)), ((151433/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((10141/31250),(762611/1000000)), ((146119/1000000),(620423/1000000)), ((107789/250000),(50877/62500)), ((23147/50000),(860049/1000000)), ((76299/125000),(1)), ((119863/1000000),(185751/250000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (4,7,9) true, Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(107928811/125000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,1,4),false,(292987/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(707013/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(36173/250000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(716186777/3125000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (107928811/125000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (292987/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (707013/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (36173/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (716186777/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms1 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (1,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 2 4 0 3 5 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 2 7 1 3 4 5

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 7 1 3 4 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,3,5,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (1,3,4,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,5,7,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def terms12 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms13 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation15 : Relation := .fan (0,3,5) 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨3,1,2,4,8⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 3 5 1 2 4 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (1,2,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def terms22 : SignedPoly := [((-1),[(1,2,8),(2,4,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   clause12_holds S hs,
   clause13_holds S hs,
   clause14_holds S hs,
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   clause22_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 18],⟨areaIndex (4,7,8),false,(58891/200000)⟩⟩, .regular ⟨.polynomial 1,[1, 12],⟨areaIndex (3,7,8),false,(263581/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 22, 10],⟨areaIndex (1,4,8),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 3,[35, 30, 34, 33, 7],⟨areaIndex (0,2,5),true,(51133/500000)⟩⟩,
   .regular ⟨.polynomial 4,[30, 12, 27, 16, 4],⟨areaIndex (1,4,8),true,(244041/1000000)⟩⟩, .regular ⟨.polynomial 5,[18, 11, 16, 14, 4],⟨areaIndex (2,3,7),true,(117491/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[35, 18, 13, 36, 34, 20, 6],⟨areaIndex (0,5,8),true,(63111/500000)⟩⟩, .regular ⟨.polynomial 7,[17, 32, 26, 1, 29, 20, 9],⟨areaIndex (2,5,7),true,(95727/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[31, 19, 16, 33, 28, 21, 5],⟨areaIndex (2,3,7),true,(1537/8000)⟩⟩, .regular ⟨.polynomial 9,[37, 2, 16],⟨areaIndex (0,3,5),true,(156111/500000)⟩⟩,
   .regular ⟨.polynomial 10,[12, 5, 18],⟨areaIndex (1,3,8),false,(34829/62500)⟩⟩, .regular ⟨.polynomial 11,[3, 22, 16],⟨areaIndex (2,5,8),true,(281727/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(281727/1000000)⟩, ⟨areaIndex (1,3,8),false,(34829/62500)⟩, ⟨areaIndex (0,3,5),true,(156111/500000)⟩,
   ⟨areaIndex (2,3,7),true,(1537/8000)⟩, ⟨areaIndex (2,5,7),true,(95727/1000000)⟩, ⟨areaIndex (0,5,8),true,(63111/500000)⟩,
   ⟨areaIndex (2,3,7),true,(117491/1000000)⟩, ⟨areaIndex (1,4,8),true,(244041/1000000)⟩, ⟨areaIndex (0,2,5),true,(51133/500000)⟩,
   ⟨areaIndex (1,4,8),false,(104461/200000)⟩, ⟨areaIndex (3,7,8),false,(263581/1000000)⟩, ⟨areaIndex (4,7,8),false,(58891/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.support 12 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [36, 1] ⟨areaIndex (1,2,3),true,(63509/500000)⟩, .regular ⟨.polynomial 13,[0],⟨areaIndex (1,2,5),true,(63509/500000)⟩⟩,
   .regular ⟨.polynomial 14,[24],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 14,[31],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[18, 24, 11, 36, 3, 33],⟨areaIndex (2,3,8),true,(114859/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[19, 25, 12, 37, 43, 17],⟨areaIndex (2,4,8),false,(489227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[18, 26, 30, 1, 14, 8, 45],⟨areaIndex (0,5,8),true,(32967/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[19, 27, 31, 2, 6, 21],⟨areaIndex (1,3,8),false,(247661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[5, 27, 8, 3, 37, 30],⟨areaIndex (3,4,8),true,(47357/500000)⟩⟩, .regular ⟨.polynomial 15,[49, 2, 28],⟨areaIndex (0,3,5),true,(70167/200000)⟩⟩,
   .regular ⟨.polynomial 2,[24, 42, 1],⟨areaIndex (1,4,8),false,(520591/1000000)⟩⟩, .regular ⟨.polynomial 16,[10, 2, 43, 40, 25],⟨areaIndex (2,3,8),true,(114981/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(114981/500000)⟩, ⟨areaIndex (1,4,8),false,(520591/1000000)⟩, ⟨areaIndex (0,3,5),true,(70167/200000)⟩,
   ⟨areaIndex (3,4,8),true,(47357/500000)⟩, ⟨areaIndex (1,3,8),false,(247661/500000)⟩, ⟨areaIndex (0,5,8),true,(32967/200000)⟩,
   ⟨areaIndex (2,4,8),false,(489227/1000000)⟩, ⟨areaIndex (2,3,8),true,(114859/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(63509/500000)⟩, ⟨areaIndex (1,2,3),true,(63509/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 17,[41, 31, 0, 34, 9],⟨areaIndex (3,4,8),true,(94739/1000000)⟩⟩, .regular ⟨.polynomial 18,[56, 41, 3, 11, 26],⟨areaIndex (0,2,5),true,(110187/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[47, 37, 44, 17, 24],⟨areaIndex (1,2,7),true,(100601/1000000)⟩⟩, .regular ⟨.polynomial 7,[37, 0, 46, 18, 49, 40, 29],⟨areaIndex (2,5,7),true,(52669/500000)⟩⟩,
   .regular ⟨.polynomial 8,[51, 39, 3, 1, 48, 41, 5],⟨areaIndex (2,3,7),true,(48613/250000)⟩⟩, .regular ⟨.polynomial 20,[55, 36, 41, 51, 53, 39, 14],⟨areaIndex (1,4,8),true,(256923/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 48, 41],⟨areaIndex (1,2,8),true,(286601/1000000)⟩⟩, .regular ⟨.polynomial 11,[3, 42, 36],⟨areaIndex (2,5,8),true,(145669/500000)⟩⟩,
   .support 22 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [1, 14] ⟨areaIndex (1,2,4),true,(7477/50000)⟩, .support 12 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [2, 13] ⟨areaIndex (1,2,3),true,(18479/125000)⟩,
   .regular ⟨.polynomial 13,[0],⟨areaIndex (1,2,5),true,(18479/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[37, 10, 5, 55, 1, 52],⟨areaIndex (2,3,8),true,(23217/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(23217/100000)⟩, ⟨areaIndex (1,2,5),true,(18479/125000)⟩, ⟨areaIndex (1,2,3),true,(18479/125000)⟩,
   ⟨areaIndex (1,2,4),true,(7477/50000)⟩, ⟨areaIndex (2,5,8),true,(145669/500000)⟩, ⟨areaIndex (1,2,8),true,(286601/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(256923/1000000)⟩, ⟨areaIndex (2,3,7),true,(48613/250000)⟩, ⟨areaIndex (2,5,7),true,(52669/500000)⟩,
   ⟨areaIndex (1,2,7),true,(100601/1000000)⟩, ⟨areaIndex (0,2,5),true,(110187/1000000)⟩, ⟨areaIndex (3,4,8),true,(94739/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[38, 11, 6, 56, 3, 36],⟨areaIndex (2,4,8),false,(486753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[37, 12, 49, 1, 11, 15, 64],⟨areaIndex (0,5,8),true,(178199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[38, 13, 50, 2, 4, 40],⟨areaIndex (1,3,8),false,(245491/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[24, 46, 7, 3, 56, 49],⟨areaIndex (3,4,8),true,(18993/200000)⟩⟩,
   .regular ⟨.polynomial 15,[68, 2, 47],⟨areaIndex (0,3,5),true,(364199/1000000)⟩⟩, .regular ⟨.polynomial 2,[43, 61, 1],⟨areaIndex (1,4,8),false,(26017/50000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 2, 62, 59, 44],⟨areaIndex (2,3,8),true,(14513/62500)⟩⟩, .regular ⟨.polynomial 17,[60, 50, 0, 53, 28],⟨areaIndex (3,4,8),true,(94969/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[75, 60, 3, 9, 45],⟨areaIndex (0,2,5),true,(119557/1000000)⟩⟩, .regular ⟨.polynomial 19,[66, 56, 63, 16, 43],⟨areaIndex (1,2,7),true,(50711/500000)⟩⟩,
   .regular ⟨.polynomial 7,[56, 0, 65, 17, 68, 59, 48],⟨areaIndex (2,5,7),true,(52849/500000)⟩⟩, .regular ⟨.polynomial 8,[70, 58, 3, 1, 67, 60, 5],⟨areaIndex (2,3,7),true,(9737/50000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(9737/50000)⟩, ⟨areaIndex (2,5,7),true,(52849/500000)⟩, ⟨areaIndex (1,2,7),true,(50711/500000)⟩,
   ⟨areaIndex (0,2,5),true,(119557/1000000)⟩, ⟨areaIndex (3,4,8),true,(94969/1000000)⟩, ⟨areaIndex (2,3,8),true,(14513/62500)⟩,
   ⟨areaIndex (1,4,8),false,(26017/50000)⟩, ⟨areaIndex (0,3,5),true,(364199/1000000)⟩, ⟨areaIndex (3,4,8),true,(18993/200000)⟩,
   ⟨areaIndex (1,3,8),false,(245491/500000)⟩, ⟨areaIndex (0,5,8),true,(178199/1000000)⟩, ⟨areaIndex (2,4,8),false,(486753/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 20,[15, 55, 60, 70, 17, 58, 33],⟨areaIndex (1,4,8),true,(258199/1000000)⟩⟩, .regular ⟨.polynomial 21,[3, 67, 60],⟨areaIndex (1,2,8),true,(143711/500000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 61, 55],⟨areaIndex (2,5,8),true,(145849/500000)⟩⟩, .support 22 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [1, 14] ⟨areaIndex (1,2,4),true,(150663/1000000)⟩,
   .support 12 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [2, 13] ⟨areaIndex (1,2,3),true,(5979/40000)⟩, .regular ⟨.polynomial 13,[0],⟨areaIndex (1,2,5),true,(5979/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[56, 10, 5, 74, 1, 71],⟨areaIndex (2,3,8),true,(232383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[57, 11, 6, 75, 3, 55],⟨areaIndex (2,4,8),false,(486373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[56, 12, 68, 1, 11, 15, 83],⟨areaIndex (0,5,8),true,(183553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[57, 13, 69, 2, 4, 59],⟨areaIndex (1,3,8),false,(490523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[43, 65, 7, 3, 75, 68],⟨areaIndex (3,4,8),true,(94987/1000000)⟩⟩, .regular ⟨.polynomial 15,[87, 2, 66],⟨areaIndex (0,3,5),true,(369553/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(369553/1000000)⟩, ⟨areaIndex (3,4,8),true,(94987/1000000)⟩, ⟨areaIndex (1,3,8),false,(490523/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(183553/1000000)⟩, ⟨areaIndex (2,4,8),false,(486373/1000000)⟩, ⟨areaIndex (2,3,8),true,(232383/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(5979/40000)⟩, ⟨areaIndex (1,2,3),true,(5979/40000)⟩, ⟨areaIndex (1,2,4),true,(150663/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(145849/500000)⟩, ⟨areaIndex (1,2,8),true,(143711/500000)⟩, ⟨areaIndex (1,4,8),true,(258199/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 2,[62, 80, 1],⟨areaIndex (1,4,8),false,(260159/500000)⟩⟩, .regular ⟨.polynomial 18,[92, 77, 1, 7, 62],⟨areaIndex (0,2,5),true,(12097/100000)⟩⟩,
   .regular ⟨.polynomial 19,[83, 73, 80, 14, 60],⟨areaIndex (1,2,7),true,(25381/250000)⟩⟩, .regular ⟨.polynomial 7,[73, 0, 82, 15, 85, 76, 65],⟨areaIndex (2,5,7),true,(105743/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[87, 75, 5, 1, 84, 77, 3],⟨areaIndex (2,3,7),true,(19477/100000)⟩⟩, .regular ⟨.polynomial 20,[13, 72, 77, 87, 15, 75, 50],⟨areaIndex (1,4,8),true,(258399/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 84, 77],⟨areaIndex (1,2,8),true,(71881/250000)⟩⟩, .regular ⟨.polynomial 11,[3, 78, 72],⟨areaIndex (2,5,8),true,(291743/1000000)⟩⟩,
   .support 22 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [1, 12] ⟨areaIndex (1,2,4),true,(18853/125000)⟩, .support 12 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [2, 11] ⟨areaIndex (1,2,3),true,(149657/1000000)⟩,
   .regular ⟨.polynomial 13,[0],⟨areaIndex (1,2,5),true,(149657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[73, 12, 5, 91, 1, 88],⟨areaIndex (2,3,8),true,(46481/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(46481/200000)⟩, ⟨areaIndex (1,2,5),true,(149657/1000000)⟩, ⟨areaIndex (1,2,3),true,(149657/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(18853/125000)⟩, ⟨areaIndex (2,5,8),true,(291743/1000000)⟩, ⟨areaIndex (1,2,8),true,(71881/250000)⟩,
   ⟨areaIndex (1,4,8),true,(258399/1000000)⟩, ⟨areaIndex (2,3,7),true,(19477/100000)⟩, ⟨areaIndex (2,5,7),true,(105743/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(25381/250000)⟩, ⟨areaIndex (0,2,5),true,(12097/100000)⟩, ⟨areaIndex (1,4,8),false,(260159/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[72, 13, 84, 0, 10, 12, 99],⟨areaIndex (0,5,8),true,(185439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[73, 14, 85, 1, 3, 75],⟨areaIndex (1,3,8),false,(245241/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[59, 81, 6, 2, 91, 84],⟨areaIndex (3,4,8),true,(94989/1000000)⟩⟩, .regular ⟨.polynomial 15,[103, 2, 82],⟨areaIndex (0,3,5),true,(371439/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[78, 96, 1],⟨areaIndex (1,4,8),false,(130079/250000)⟩⟩, .regular ⟨.polynomial 18,[108, 93, 1, 6, 78],⟨areaIndex (0,2,5),true,(121323/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[99, 89, 96, 13, 76],⟨areaIndex (1,2,7),true,(50767/500000)⟩⟩, .regular ⟨.polynomial 8,[102, 90, 4, 0, 99, 92, 2],⟨areaIndex (2,3,7),true,(194773/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 87, 92, 102, 13, 90, 65],⟨areaIndex (1,4,8),true,(10337/40000)⟩⟩, .regular ⟨.polynomial 21,[2, 99, 92],⟨areaIndex (1,2,8),true,(143767/500000)⟩⟩,
   .support 12 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [0, 8] ⟨areaIndex (1,2,3),true,(74837/500000)⟩, .regular ⟨.polynomial 13,[0],⟨areaIndex (1,2,5),true,(74837/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(74837/500000)⟩, ⟨areaIndex (1,2,3),true,(74837/500000)⟩, ⟨areaIndex (1,2,8),true,(143767/500000)⟩,
   ⟨areaIndex (1,4,8),true,(10337/40000)⟩, ⟨areaIndex (2,3,7),true,(194773/1000000)⟩, ⟨areaIndex (1,2,7),true,(50767/500000)⟩,
   ⟨areaIndex (0,2,5),true,(121323/1000000)⟩, ⟨areaIndex (1,4,8),false,(130079/250000)⟩, ⟨areaIndex (0,3,5),true,(371439/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(94989/1000000)⟩, ⟨areaIndex (1,3,8),false,(245241/500000)⟩, ⟨areaIndex (0,5,8),true,(185439/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[86, 9, 3, 104, 1, 101],⟨areaIndex (2,3,8),true,(232407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[85, 10, 97, 0, 7, 9, 112],⟨areaIndex (0,5,8),true,(186087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[86, 11, 98, 1, 3, 88],⟨areaIndex (1,3,8),false,(490477/1000000)⟩⟩, .regular ⟨.polynomial 15,[115, 1, 94],⟨areaIndex (0,3,5),true,(372087/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[119, 104, 0, 4, 89],⟨areaIndex (0,2,5),true,(121427/1000000)⟩⟩, .regular ⟨.polynomial 19,[110, 100, 107, 9, 87],⟨areaIndex (1,2,7),true,(20307/200000)⟩⟩,
   .regular ⟨.polynomial 21,[0, 108, 101],⟨areaIndex (1,2,8),true,(57507/200000)⟩⟩, .support 12 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [0, 4] ⟨areaIndex (1,2,3),true,(37419/250000)⟩,
   .regular ⟨.polynomial 13,[0],⟨areaIndex (1,2,5),true,(37419/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[93, 18, 105, 8, 4, 5, 120],⟨areaIndex (0,5,8),true,(46577/250000)⟩⟩,
   .regular ⟨.polynomial 15,[122, 0, 101],⟨areaIndex (0,3,5),true,(93077/250000)⟩⟩, .regular ⟨.polynomial 18,[126, 111, 0, 2, 96],⟨areaIndex (0,2,5),true,(121461/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(121461/1000000)⟩, ⟨areaIndex (0,3,5),true,(93077/250000)⟩, ⟨areaIndex (0,5,8),true,(46577/250000)⟩,
   ⟨areaIndex (1,2,5),true,(37419/250000)⟩, ⟨areaIndex (1,2,3),true,(37419/250000)⟩, ⟨areaIndex (1,2,8),true,(57507/200000)⟩,
   ⟨areaIndex (1,2,7),true,(20307/200000)⟩, ⟨areaIndex (0,2,5),true,(121427/1000000)⟩, ⟨areaIndex (0,3,5),true,(372087/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(490477/1000000)⟩, ⟨areaIndex (0,5,8),true,(186087/1000000)⟩, ⟨areaIndex (2,3,8),true,(232407/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[96, 21, 108, 11, 0, 1, 123],⟨areaIndex (0,5,8),true,(186383/1000000)⟩⟩, .regular ⟨.polynomial 15,[125, 0, 104],⟨areaIndex (0,3,5),true,(372383/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[129, 114, 0, 5, 99],⟨areaIndex (0,2,5),true,(1898/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[99, 24, 111, 14, 0, 1, 126],⟨areaIndex (0,5,8),true,(186409/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[128, 0, 107],⟨areaIndex (0,3,5),true,(372409/1000000)⟩⟩, .regular ⟨.polynomial 18,[132, 117, 0, 8, 102],⟨areaIndex (0,2,5),true,(30369/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[102, 27, 114, 17, 0, 1, 129],⟨areaIndex (0,5,8),true,(93209/500000)⟩⟩, .regular ⟨.polynomial 15,[131, 0, 110],⟨areaIndex (0,3,5),true,(186209/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(186209/500000)⟩, ⟨areaIndex (0,5,8),true,(93209/500000)⟩, ⟨areaIndex (0,2,5),true,(30369/250000)⟩,
   ⟨areaIndex (0,3,5),true,(372409/1000000)⟩, ⟨areaIndex (0,5,8),true,(186409/1000000)⟩, ⟨areaIndex (0,2,5),true,(1898/15625)⟩,
   ⟨areaIndex (0,3,5),true,(372383/1000000)⟩, ⟨areaIndex (0,5,8),true,(186383/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(186209/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,8),true,(57507/200000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,4,8),false,(130079/250000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (3,4,8),true,(94989/1000000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmppmpStage1
