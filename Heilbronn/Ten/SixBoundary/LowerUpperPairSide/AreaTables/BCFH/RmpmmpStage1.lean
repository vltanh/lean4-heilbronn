module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmpmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(87531/125000)), ((21139/200000),(201211/500000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(907/1000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(756817/1000000)), ((119863/1000000),(278187/500000)), ((129243/1000000),(755099/1000000)), ((36801/100000),(894981/1000000)), ((365581/500000),(1)), ((119863/1000000),(689673/1000000))]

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (3,5,8) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(37871881/40000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(18448733261/25000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(7960094417/20000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (37871881/40000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (18448733261/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (7960094417/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 3 2 5 7 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 3 5 2 4 7 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 7 8 2 3 4 5

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (0,2,4,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,2,4,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,2,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,5,7,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (3,5,7,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (4,5,7,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def terms17 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (0,3,5) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (2,3,5) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,4,5,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,2,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (1,2,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (1,2,3) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30]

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
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 24, 14],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 17, 14],⟨areaIndex (3,5,7),false,(380399/500000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 16, 10],⟨areaIndex (2,5,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[36, 28, 34, 32, 9],⟨areaIndex (0,2,5),true,(99181/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[33, 15, 32, 18, 3],⟨areaIndex (2,4,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 5,[23, 17, 22, 19, 5],⟨areaIndex (2,3,8),true,(11069/100000)⟩⟩,
   .regular ⟨.polynomial 6,[23, 17, 0, 19, 3],⟨areaIndex (2,3,7),true,(26897/250000)⟩⟩, .regular ⟨.polynomial 7,[22, 16, 19, 17, 8],⟨areaIndex (4,5,8),true,(95573/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[21, 27, 19, 29, 20, 28, 11],⟨areaIndex (5,7,8),true,(26213/200000)⟩⟩, .regular ⟨.polynomial 9,[4, 18, 16, 26, 20, 19, 7],⟨areaIndex (2,4,8),true,(21813/200000)⟩⟩,
   .regular ⟨.polynomial 10,[28, 1, 20, 21, 27, 17, 10],⟨areaIndex (3,7,8),true,(25157/250000)⟩⟩, .regular ⟨.polynomial 11,[16, 39, 6],⟨areaIndex (0,4,7),false,(341677/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(341677/500000)⟩, ⟨areaIndex (3,7,8),true,(25157/250000)⟩, ⟨areaIndex (2,4,8),true,(21813/200000)⟩,
   ⟨areaIndex (5,7,8),true,(26213/200000)⟩, ⟨areaIndex (4,5,8),true,(95573/1000000)⟩, ⟨areaIndex (2,3,7),true,(26897/250000)⟩,
   ⟨areaIndex (2,3,8),true,(11069/100000)⟩, ⟨areaIndex (2,4,7),true,(105223/1000000)⟩, ⟨areaIndex (0,2,5),true,(99181/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(695577/1000000)⟩, ⟨areaIndex (3,5,7),false,(380399/500000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[17, 36, 2],⟨areaIndex (0,2,8),false,(84939/125000)⟩⟩, .regular ⟨.polynomial 13,[35, 33, 6],⟨areaIndex (1,2,3),true,(73397/250000)⟩⟩,
   .regular ⟨.polynomial 14,[27, 25, 5],⟨areaIndex (2,5,8),true,(63413/200000)⟩⟩, .regular ⟨.polynomial 15,[24, 4, 6],⟨areaIndex (3,5,7),true,(324693/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 23, 7],⟨areaIndex (4,5,7),true,(159819/500000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (1,2,5),true,(73397/250000)⟩⟩,
   .regular ⟨.polynomial 18,[28],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[6, 30, 42, 47, 48, 9],⟨areaIndex (2,4,7),true,(109909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[8, 27, 43, 44, 50, 38, 13],⟨areaIndex (2,3,8),true,(74293/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,4, false⟩,[9, 28, 44, 45, 50, 1],⟨areaIndex (2,4,8),true,(54703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[3, 6, 35, 15, 55, 54, 53],⟨areaIndex (0,1,7),true,(101023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[4, 32, 8, 2, 19, 50],⟨areaIndex (0,5,8),true,(107701/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(107701/1000000)⟩, ⟨areaIndex (0,1,7),true,(101023/1000000)⟩, ⟨areaIndex (2,4,8),true,(54703/500000)⟩,
   ⟨areaIndex (2,3,8),true,(74293/500000)⟩, ⟨areaIndex (2,4,7),true,(109909/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(73397/250000)⟩, ⟨areaIndex (4,5,7),true,(159819/500000)⟩, ⟨areaIndex (3,5,7),true,(324693/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(63413/200000)⟩, ⟨areaIndex (1,2,3),true,(73397/250000)⟩, ⟨areaIndex (0,2,8),false,(84939/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[5, 33, 9, 3, 5],⟨areaIndex (2,5,8),false,(332707/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[6, 34, 10, 4, 40, 35],⟨areaIndex (4,5,8),true,(10367/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[26, 9, 39, 6, 7, 36],⟨areaIndex (3,5,7),false,(688429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[27, 10, 40, 7, 27],⟨areaIndex (4,5,7),false,(169667/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[3, 19, 39, 41, 45, 7],⟨areaIndex (2,3,7),true,(58881/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[4, 20, 40, 42, 44, 7],⟨areaIndex (2,4,7),true,(56143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 21, 37, 4, 48, 47, 1],⟨areaIndex (2,3,8),true,(196853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[3, 22, 38, 5, 46, 1],⟨areaIndex (2,4,8),true,(112253/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[43, 21],⟨areaIndex (2,3,5),true,(350239/500000)⟩⟩, .regular ⟨.polynomial 20,[59, 9, 42],⟨areaIndex (0,3,5),true,(293701/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[15, 3, 43],⟨areaIndex (2,5,8),false,(617147/1000000)⟩⟩, .regular ⟨.polynomial 6,[2, 46, 4, 48, 0],⟨areaIndex (2,3,7),true,(135221/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(135221/1000000)⟩, ⟨areaIndex (2,5,8),false,(617147/1000000)⟩, ⟨areaIndex (0,3,5),true,(293701/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(350239/500000)⟩, ⟨areaIndex (2,4,8),true,(112253/1000000)⟩, ⟨areaIndex (2,3,8),true,(196853/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(56143/500000)⟩, ⟨areaIndex (2,3,7),true,(58881/500000)⟩, ⟨areaIndex (4,5,7),false,(169667/250000)⟩,
   ⟨areaIndex (3,5,7),false,(688429/1000000)⟩, ⟨areaIndex (4,5,8),true,(10367/100000)⟩, ⟨areaIndex (2,5,8),false,(332707/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 22,[51, 47, 4, 49, 1],⟨areaIndex (2,4,7),true,(121497/1000000)⟩⟩, .regular ⟨.polynomial 23,[68, 4, 3, 19, 39],⟨areaIndex (0,2,5),true,(76437/500000)⟩⟩,
   .regular ⟨.polynomial 24,[0, 47, 4, 23, 19],⟨areaIndex (0,5,8),true,(23669/200000)⟩⟩, .regular ⟨.polynomial 8,[52, 58, 50, 60, 24, 59, 42],⟨areaIndex (5,7,8),true,(68083/500000)⟩⟩,
   .regular ⟨.polynomial 9,[3, 49, 47, 7, 51, 50, 13],⟨areaIndex (2,4,8),true,(30901/250000)⟩⟩, .regular ⟨.polynomial 10,[59, 1, 51, 52, 8, 48, 41],⟨areaIndex (3,7,8),true,(101997/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[68, 3, 51],⟨areaIndex (0,3,5),true,(60869/200000)⟩⟩, .regular ⟨.polynomial 13,[65, 63, 7],⟨areaIndex (1,2,3),true,(321221/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[44, 7, 57],⟨areaIndex (4,5,7),false,(16677/25000)⟩⟩, .regular ⟨.polynomial 14,[58, 56, 5],⟨areaIndex (2,5,8),true,(161083/500000)⟩⟩,
   .regular ⟨.polynomial 15,[55, 4, 6],⟨areaIndex (3,5,7),true,(331163/1000000)⟩⟩, .regular ⟨.polynomial 16,[21, 54, 7],⟨areaIndex (4,5,7),true,(83209/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(83209/250000)⟩, ⟨areaIndex (3,5,7),true,(331163/1000000)⟩, ⟨areaIndex (2,5,8),true,(161083/500000)⟩,
   ⟨areaIndex (4,5,7),false,(16677/25000)⟩, ⟨areaIndex (1,2,3),true,(321221/1000000)⟩, ⟨areaIndex (0,3,5),true,(60869/200000)⟩,
   ⟨areaIndex (3,7,8),true,(101997/1000000)⟩, ⟨areaIndex (2,4,8),true,(30901/250000)⟩, ⟨areaIndex (5,7,8),true,(68083/500000)⟩,
   ⟨areaIndex (0,5,8),true,(23669/200000)⟩, ⟨areaIndex (0,2,5),true,(76437/500000)⟩, ⟨areaIndex (2,4,7),true,(121497/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 17,[4],⟨areaIndex (1,2,5),true,(321221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[30, 2, 62, 13, 0, 70],⟨areaIndex (1,5,7),true,(89713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[31, 59, 4, 19, 12, 7],⟨areaIndex (0,5,8),true,(61889/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[32, 60, 5, 20, 66, 61],⟨areaIndex (4,5,8),true,(104193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[52, 4, 65, 15, 33, 62],⟨areaIndex (3,5,7),false,(676507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[8, 13, 60, 1, 71, 20, 17],⟨areaIndex (2,3,8),true,(202193/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[65, 12],⟨areaIndex (2,3,5),true,(701847/1000000)⟩⟩, .regular ⟨.polynomial 20,[81, 4, 64],⟨areaIndex (0,3,5),true,(154889/500000)⟩⟩,
   .regular ⟨.polynomial 21,[37, 2, 65],⟨areaIndex (2,5,8),false,(611807/1000000)⟩⟩, .regular ⟨.polynomial 6,[2, 68, 3, 70, 0],⟨areaIndex (2,3,7),true,(137421/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[73, 69, 17, 71, 1],⟨areaIndex (2,4,7),true,(62141/500000)⟩⟩, .regular ⟨.polynomial 23,[90, 4, 3, 10, 61],⟨areaIndex (0,2,5),true,(83207/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(83207/500000)⟩, ⟨areaIndex (2,4,7),true,(62141/500000)⟩, ⟨areaIndex (2,3,7),true,(137421/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(611807/1000000)⟩, ⟨areaIndex (0,3,5),true,(154889/500000)⟩, ⟨areaIndex (2,3,5),true,(701847/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(202193/1000000)⟩, ⟨areaIndex (3,5,7),false,(676507/1000000)⟩, ⟨areaIndex (4,5,8),true,(104193/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(61889/500000)⟩, ⟨areaIndex (1,5,7),true,(89713/500000)⟩, ⟨areaIndex (1,2,5),true,(321221/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 24,[0, 69, 4, 14, 41],⟨areaIndex (0,5,8),true,(15887/125000)⟩⟩, .regular ⟨.polynomial 8,[74, 80, 72, 82, 15, 81, 64],⟨areaIndex (5,7,8),true,(2737/20000)⟩⟩,
   .regular ⟨.polynomial 9,[3, 71, 69, 7, 73, 72, 9],⟨areaIndex (2,4,8),true,(126353/1000000)⟩⟩, .regular ⟨.polynomial 10,[81, 1, 73, 74, 8, 70, 63],⟨areaIndex (3,7,8),true,(102233/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[90, 3, 73],⟨areaIndex (0,3,5),true,(39137/125000)⟩⟩, .regular ⟨.polynomial 13,[87, 85, 7],⟨areaIndex (1,2,3),true,(323421/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[66, 7, 79],⟨areaIndex (4,5,7),false,(132859/200000)⟩⟩, .regular ⟨.polynomial 14,[80, 78, 5],⟨areaIndex (2,5,8),true,(6457/20000)⟩⟩,
   .regular ⟨.polynomial 15,[77, 4, 6],⟨areaIndex (3,5,7),true,(332083/1000000)⟩⟩, .regular ⟨.polynomial 16,[17, 76, 7],⟨areaIndex (4,5,7),true,(334043/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[4],⟨areaIndex (1,2,5),true,(323421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[75, 80, 10, 97, 48, 91, 21],⟨areaIndex (1,7,8),true,(102979/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(102979/1000000)⟩, ⟨areaIndex (1,2,5),true,(323421/1000000)⟩, ⟨areaIndex (4,5,7),true,(334043/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(332083/1000000)⟩, ⟨areaIndex (2,5,8),true,(6457/20000)⟩, ⟨areaIndex (4,5,7),false,(132859/200000)⟩,
   ⟨areaIndex (1,2,3),true,(323421/1000000)⟩, ⟨areaIndex (0,3,5),true,(39137/125000)⟩, ⟨areaIndex (3,7,8),true,(102233/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(126353/1000000)⟩, ⟨areaIndex (5,7,8),true,(2737/20000)⟩, ⟨areaIndex (0,5,8),true,(15887/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[53, 3, 85, 14, 1, 93],⟨areaIndex (1,5,7),true,(90279/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[54, 82, 5, 19, 13, 8],⟨areaIndex (0,5,8),true,(128511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[55, 83, 6, 20, 89, 84],⟨areaIndex (4,5,8),true,(104263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[75, 5, 88, 16, 56, 85],⟨areaIndex (3,5,7),false,(336821/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[9, 14, 83, 1, 94, 21, 18],⟨areaIndex (2,3,8),true,(203083/1000000)⟩⟩, .regular ⟨.polynomial 19,[88, 13],⟨areaIndex (2,3,5),true,(702083/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[104, 4, 87],⟨areaIndex (0,3,5),true,(314511/1000000)⟩⟩, .regular ⟨.polynomial 27,[101, 7, 90],⟨areaIndex (1,2,8),true,(288979/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[61, 3, 89],⟨areaIndex (2,5,8),false,(610917/1000000)⟩⟩, .regular ⟨.polynomial 28,[10, 92, 1, 94, 0],⟨areaIndex (1,2,7),true,(3729/40000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 93, 5, 95, 1],⟨areaIndex (2,3,7),true,(137793/1000000)⟩⟩, .regular ⟨.polynomial 22,[98, 94, 20, 96, 2],⟨areaIndex (2,4,7),true,(62441/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(62441/500000)⟩, ⟨areaIndex (2,3,7),true,(137793/1000000)⟩, ⟨areaIndex (1,2,7),true,(3729/40000)⟩,
   ⟨areaIndex (2,5,8),false,(610917/1000000)⟩, ⟨areaIndex (1,2,8),true,(288979/1000000)⟩, ⟨areaIndex (0,3,5),true,(314511/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(702083/1000000)⟩, ⟨areaIndex (2,3,8),true,(203083/1000000)⟩, ⟨areaIndex (3,5,7),false,(336821/500000)⟩,
   ⟨areaIndex (4,5,8),true,(104263/1000000)⟩, ⟨areaIndex (0,5,8),true,(128511/1000000)⟩, ⟨areaIndex (1,5,7),true,(90279/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 23,[115, 6, 5, 13, 86],⟨areaIndex (0,2,5),true,(168671/1000000)⟩⟩, .regular ⟨.polynomial 24,[0, 94, 6, 17, 66],⟨areaIndex (0,5,8),true,(64623/500000)⟩⟩,
   .regular ⟨.polynomial 8,[99, 105, 97, 107, 18, 106, 89],⟨areaIndex (5,7,8),true,(136941/1000000)⟩⟩, .regular ⟨.polynomial 9,[3, 96, 94, 9, 98, 97, 11],⟨areaIndex (2,4,8),true,(63503/500000)⟩⟩,
   .regular ⟨.polynomial 10,[106, 1, 98, 99, 10, 95, 88],⟨areaIndex (3,7,8),true,(10227/100000)⟩⟩, .regular ⟨.polynomial 25,[115, 3, 98],⟨areaIndex (0,3,5),true,(157623/500000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 110, 7],⟨areaIndex (1,2,3),true,(162009/500000)⟩⟩, .regular ⟨.polynomial 29,[9, 19, 102],⟨areaIndex (1,2,8),true,(72301/250000)⟩⟩,
   .regular ⟨.polynomial 26,[92, 8, 105],⟨areaIndex (4,5,7),false,(132739/200000)⟩⟩, .regular ⟨.polynomial 14,[106, 104, 6],⟨areaIndex (2,5,8),true,(322941/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[103, 5, 7],⟨areaIndex (3,5,7),true,(332211/1000000)⟩⟩, .regular ⟨.polynomial 16,[20, 102, 8],⟨areaIndex (4,5,7),true,(83551/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(83551/250000)⟩, ⟨areaIndex (3,5,7),true,(332211/1000000)⟩, ⟨areaIndex (2,5,8),true,(322941/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(132739/200000)⟩, ⟨areaIndex (1,2,8),true,(72301/250000)⟩, ⟨areaIndex (1,2,3),true,(162009/500000)⟩,
   ⟨areaIndex (0,3,5),true,(157623/500000)⟩, ⟨areaIndex (3,7,8),true,(10227/100000)⟩, ⟨areaIndex (2,4,8),true,(63503/500000)⟩,
   ⟨areaIndex (5,7,8),true,(136941/1000000)⟩, ⟨areaIndex (0,5,8),true,(64623/500000)⟩, ⟨areaIndex (0,2,5),true,(168671/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 17,[5],⟨areaIndex (1,2,5),true,(162009/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[101, 106, 11, 123, 74, 117, 24],⟨areaIndex (1,7,8),true,(103099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[79, 3, 111, 15, 1, 119],⟨areaIndex (1,5,7),true,(90411/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[80, 108, 5, 22, 14, 9],⟨areaIndex (0,5,8),true,(129539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[81, 109, 6, 23, 115, 110],⟨areaIndex (4,5,8),true,(6517/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[101, 5, 114, 17, 82, 111],⟨areaIndex (3,5,7),false,(10516/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[21, 15, 113, 115, 5, 10],⟨areaIndex (1,2,7),true,(1867/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[10, 16, 110, 2, 121, 25, 20],⟨areaIndex (2,3,8),true,(203251/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[115, 15],⟨areaIndex (2,3,5),true,(17553/25000)⟩⟩, .regular ⟨.polynomial 20,[131, 5, 114],⟨areaIndex (0,3,5),true,(315539/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 8, 117],⟨areaIndex (1,2,8),true,(289449/1000000)⟩⟩, .regular ⟨.polynomial 21,[88, 3, 116],⟨areaIndex (2,5,8),false,(610749/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(610749/1000000)⟩, ⟨areaIndex (1,2,8),true,(289449/1000000)⟩, ⟨areaIndex (0,3,5),true,(315539/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(17553/25000)⟩, ⟨areaIndex (2,3,8),true,(203251/1000000)⟩, ⟨areaIndex (1,2,7),true,(1867/20000)⟩,
   ⟨areaIndex (3,5,7),false,(10516/15625)⟩, ⟨areaIndex (4,5,8),true,(6517/62500)⟩, ⟨areaIndex (0,5,8),true,(129539/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(90411/500000)⟩, ⟨areaIndex (1,7,8),true,(103099/1000000)⟩, ⟨areaIndex (1,2,5),true,(162009/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 28,[11, 119, 1, 121, 0],⟨areaIndex (1,2,7),true,(93413/1000000)⟩⟩, .regular ⟨.polynomial 6,[4, 120, 5, 122, 1],⟨areaIndex (2,3,7),true,(68931/500000)⟩⟩,
   .regular ⟨.polynomial 22,[125, 121, 22, 123, 2],⟨areaIndex (2,4,7),true,(15627/125000)⟩⟩, .regular ⟨.polynomial 23,[142, 6, 5, 14, 113],⟨areaIndex (0,2,5),true,(423/2500)⟩⟩,
   .regular ⟨.polynomial 24,[0, 121, 6, 18, 93],⟨areaIndex (0,5,8),true,(129697/1000000)⟩⟩, .regular ⟨.polynomial 8,[126, 132, 124, 134, 19, 133, 116],⟨areaIndex (5,7,8),true,(68477/500000)⟩⟩,
   .regular ⟨.polynomial 9,[3, 123, 121, 9, 125, 124, 12],⟨areaIndex (2,4,8),true,(63573/500000)⟩⟩, .regular ⟨.polynomial 10,[133, 1, 125, 126, 10, 122, 115],⟨areaIndex (3,7,8),true,(25569/250000)⟩⟩,
   .regular ⟨.polynomial 25,[142, 3, 125],⟨areaIndex (0,3,5),true,(315697/1000000)⟩⟩, .regular ⟨.polynomial 13,[8, 137, 7],⟨areaIndex (1,2,3),true,(12971/40000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 20, 129],⟨areaIndex (1,2,8),true,(36189/125000)⟩⟩, .regular ⟨.polynomial 26,[119, 8, 132],⟨areaIndex (4,5,7),false,(663561/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(663561/1000000)⟩, ⟨areaIndex (1,2,8),true,(36189/125000)⟩, ⟨areaIndex (1,2,3),true,(12971/40000)⟩,
   ⟨areaIndex (0,3,5),true,(315697/1000000)⟩, ⟨areaIndex (3,7,8),true,(25569/250000)⟩, ⟨areaIndex (2,4,8),true,(63573/500000)⟩,
   ⟨areaIndex (5,7,8),true,(68477/500000)⟩, ⟨areaIndex (0,5,8),true,(129697/1000000)⟩, ⟨areaIndex (0,2,5),true,(423/2500)⟩,
   ⟨areaIndex (2,4,7),true,(15627/125000)⟩, ⟨areaIndex (2,3,7),true,(68931/500000)⟩, ⟨areaIndex (1,2,7),true,(93413/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 14,[133, 131, 6],⟨areaIndex (2,5,8),true,(161477/500000)⟩⟩, .regular ⟨.polynomial 15,[130, 5, 7],⟨areaIndex (3,5,7),true,(33223/100000)⟩⟩,
   .regular ⟨.polynomial 16,[21, 129, 8],⟨areaIndex (4,5,7),true,(167113/500000)⟩⟩, .regular ⟨.polynomial 17,[5],⟨areaIndex (1,2,5),true,(12971/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[128, 133, 11, 150, 101, 144, 25],⟨areaIndex (1,7,8),true,(103127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[106, 3, 138, 15, 1, 146],⟨areaIndex (1,5,7),true,(180923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[107, 135, 5, 22, 14, 9],⟨areaIndex (0,5,8),true,(64879/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[108, 136, 6, 23, 142, 137],⟨areaIndex (4,5,8),true,(52137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[128, 5, 141, 17, 109, 138],⟨areaIndex (3,5,7),false,(672887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[21, 15, 140, 142, 5, 10],⟨areaIndex (1,2,7),true,(46731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[10, 16, 137, 2, 148, 25, 20],⟨areaIndex (2,3,8),true,(50821/250000)⟩⟩, .regular ⟨.polynomial 19,[142, 15],⟨areaIndex (2,3,5),true,(351063/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(351063/500000)⟩, ⟨areaIndex (2,3,8),true,(50821/250000)⟩, ⟨areaIndex (1,2,7),true,(46731/500000)⟩,
   ⟨areaIndex (3,5,7),false,(672887/1000000)⟩, ⟨areaIndex (4,5,8),true,(52137/500000)⟩, ⟨areaIndex (0,5,8),true,(64879/500000)⟩,
   ⟨areaIndex (1,5,7),true,(180923/1000000)⟩, ⟨areaIndex (1,7,8),true,(103127/1000000)⟩, ⟨areaIndex (1,2,5),true,(12971/40000)⟩,
   ⟨areaIndex (4,5,7),true,(167113/500000)⟩, ⟨areaIndex (3,5,7),true,(33223/100000)⟩, ⟨areaIndex (2,5,8),true,(161477/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 20,[158, 5, 141],⟨areaIndex (0,3,5),true,(157879/500000)⟩⟩, .regular ⟨.polynomial 27,[3, 8, 144],⟨areaIndex (1,2,8),true,(289589/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[115, 3, 143],⟨areaIndex (2,5,8),false,(152679/250000)⟩⟩, .regular ⟨.polynomial 28,[11, 146, 1, 148, 0],⟨areaIndex (1,2,7),true,(93479/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 147, 5, 149, 1],⟨areaIndex (2,3,7),true,(34469/250000)⟩⟩, .regular ⟨.polynomial 22,[152, 148, 22, 150, 2],⟨areaIndex (2,4,7),true,(31261/250000)⟩⟩,
   .regular ⟨.polynomial 23,[169, 6, 5, 14, 140],⟨areaIndex (0,2,5),true,(84677/500000)⟩⟩, .regular ⟨.polynomial 24,[0, 148, 6, 18, 120],⟨areaIndex (0,5,8),true,(32449/250000)⟩⟩,
   .regular ⟨.polynomial 8,[153, 159, 151, 161, 19, 160, 143],⟨areaIndex (5,7,8),true,(27391/200000)⟩⟩, .regular ⟨.polynomial 9,[3, 150, 148, 9, 152, 151, 12],⟨areaIndex (2,4,8),true,(127177/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[160, 1, 152, 153, 10, 149, 142],⟨areaIndex (3,7,8),true,(102277/1000000)⟩⟩, .regular ⟨.polynomial 25,[169, 3, 152],⟨areaIndex (0,3,5),true,(78949/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(78949/250000)⟩, ⟨areaIndex (3,7,8),true,(102277/1000000)⟩, ⟨areaIndex (2,4,8),true,(127177/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(27391/200000)⟩, ⟨areaIndex (0,5,8),true,(32449/250000)⟩, ⟨areaIndex (0,2,5),true,(84677/500000)⟩,
   ⟨areaIndex (2,4,7),true,(31261/250000)⟩, ⟨areaIndex (2,3,7),true,(34469/250000)⟩, ⟨areaIndex (1,2,7),true,(93479/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(152679/250000)⟩, ⟨areaIndex (1,2,8),true,(289589/1000000)⟩, ⟨areaIndex (0,3,5),true,(157879/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 13,[8, 164, 7],⟨areaIndex (1,2,3),true,(64871/200000)⟩⟩, .regular ⟨.polynomial 29,[9, 20, 156],⟨areaIndex (1,2,8),true,(144803/500000)⟩⟩,
   .regular ⟨.polynomial 26,[146, 8, 159],⟨areaIndex (4,5,7),false,(663533/1000000)⟩⟩, .regular ⟨.polynomial 14,[160, 158, 6],⟨areaIndex (2,5,8),true,(64591/200000)⟩⟩,
   .regular ⟨.polynomial 15,[157, 5, 7],⟨areaIndex (3,5,7),true,(41529/125000)⟩⟩, .regular ⟨.polynomial 16,[21, 156, 8],⟨areaIndex (4,5,7),true,(334229/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[5],⟨areaIndex (1,2,5),true,(64871/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[155, 160, 11, 177, 128, 171, 25],⟨areaIndex (1,7,8),true,(51569/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[133, 3, 165, 15, 1, 173],⟨areaIndex (1,5,7),true,(180953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[134, 162, 5, 22, 14, 9],⟨areaIndex (0,5,8),true,(12981/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[154, 4, 167, 16, 135, 164],⟨areaIndex (3,5,7),false,(336429/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[20, 14, 166, 168, 4, 9],⟨areaIndex (1,2,7),true,(46747/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(46747/500000)⟩, ⟨areaIndex (3,5,7),false,(336429/500000)⟩, ⟨areaIndex (0,5,8),true,(12981/100000)⟩,
   ⟨areaIndex (1,5,7),true,(180953/1000000)⟩, ⟨areaIndex (1,7,8),true,(51569/500000)⟩, ⟨areaIndex (1,2,5),true,(64871/200000)⟩,
   ⟨areaIndex (4,5,7),true,(334229/1000000)⟩, ⟨areaIndex (3,5,7),true,(41529/125000)⟩, ⟨areaIndex (2,5,8),true,(64591/200000)⟩,
   ⟨areaIndex (4,5,7),false,(663533/1000000)⟩, ⟨areaIndex (1,2,8),true,(144803/500000)⟩, ⟨areaIndex (1,2,3),true,(64871/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[9, 15, 163, 28, 174, 24, 19],⟨areaIndex (2,3,8),true,(203291/1000000)⟩⟩, .regular ⟨.polynomial 19,[168, 14],⟨areaIndex (2,3,5),true,(702127/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[184, 4, 167],⟨areaIndex (0,3,5),true,(31581/100000)⟩⟩, .regular ⟨.polynomial 27,[3, 7, 170],⟨areaIndex (1,2,8),true,(9051/31250)⟩⟩,
   .regular ⟨.polynomial 21,[141, 3, 169],⟨areaIndex (2,5,8),false,(610709/1000000)⟩⟩, .regular ⟨.polynomial 28,[10, 172, 1, 174, 0],⟨areaIndex (1,2,7),true,(93499/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 173, 5, 175, 1],⟨areaIndex (2,3,7),true,(68939/500000)⟩⟩, .regular ⟨.polynomial 22,[178, 174, 21, 176, 2],⟨areaIndex (2,4,7),true,(2501/20000)⟩⟩,
   .regular ⟨.polynomial 23,[195, 6, 5, 13, 166],⟨areaIndex (0,2,5),true,(169397/1000000)⟩⟩, .regular ⟨.polynomial 24,[0, 174, 6, 17, 146],⟨areaIndex (0,5,8),true,(129819/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[179, 185, 177, 187, 18, 186, 169],⟨areaIndex (5,7,8),true,(34239/250000)⟩⟩, .regular ⟨.polynomial 9,[3, 176, 174, 9, 178, 177, 12],⟨areaIndex (2,4,8),true,(127183/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(127183/1000000)⟩, ⟨areaIndex (5,7,8),true,(34239/250000)⟩, ⟨areaIndex (0,5,8),true,(129819/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(169397/1000000)⟩, ⟨areaIndex (2,4,7),true,(2501/20000)⟩, ⟨areaIndex (2,3,7),true,(68939/500000)⟩,
   ⟨areaIndex (1,2,7),true,(93499/1000000)⟩, ⟨areaIndex (2,5,8),false,(610709/1000000)⟩, ⟨areaIndex (1,2,8),true,(9051/31250)⟩,
   ⟨areaIndex (0,3,5),true,(31581/100000)⟩, ⟨areaIndex (2,3,5),true,(702127/1000000)⟩, ⟨areaIndex (2,3,8),true,(203291/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 25,[194, 2, 177],⟨areaIndex (0,3,5),true,(315819/1000000)⟩⟩, .regular ⟨.polynomial 13,[7, 189, 6],⟨areaIndex (1,2,3),true,(324377/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 18, 181],⟨areaIndex (1,2,8),true,(289637/1000000)⟩⟩, .regular ⟨.polynomial 26,[171, 7, 184],⟨areaIndex (4,5,7),false,(663527/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[185, 183, 5],⟨areaIndex (2,5,8),true,(80739/250000)⟩⟩, .regular ⟨.polynomial 15,[182, 30, 6],⟨areaIndex (3,5,7),true,(332233/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[46, 181, 7],⟨areaIndex (4,5,7),true,(33423/100000)⟩⟩, .regular ⟨.polynomial 17,[5],⟨areaIndex (1,2,5),true,(324377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[180, 185, 10, 202, 153, 196, 23],⟨areaIndex (1,7,8),true,(103141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[158, 3, 190, 14, 1, 198],⟨areaIndex (1,5,7),true,(180961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[159, 187, 5, 21, 13, 9],⟨areaIndex (0,5,8),true,(129823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[18, 12, 190, 192, 3, 8],⟨areaIndex (1,2,7),true,(93503/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(93503/1000000)⟩, ⟨areaIndex (0,5,8),true,(129823/1000000)⟩, ⟨areaIndex (1,5,7),true,(180961/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(103141/1000000)⟩, ⟨areaIndex (1,2,5),true,(324377/1000000)⟩, ⟨areaIndex (4,5,7),true,(33423/100000)⟩,
   ⟨areaIndex (3,5,7),true,(332233/1000000)⟩, ⟨areaIndex (2,5,8),true,(80739/250000)⟩, ⟨areaIndex (4,5,7),false,(663527/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(289637/1000000)⟩, ⟨areaIndex (1,2,3),true,(324377/1000000)⟩, ⟨areaIndex (0,3,5),true,(315819/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[19, 13, 191, 193, 195, 12],⟨areaIndex (2,4,7),true,(125051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[9, 14, 188, 53, 199, 23, 18],⟨areaIndex (2,3,8),true,(50823/250000)⟩⟩,
   .regular ⟨.polynomial 20,[208, 3, 191],⟨areaIndex (0,3,5),true,(315823/1000000)⟩⟩, .regular ⟨.polynomial 27,[3, 6, 194],⟨areaIndex (1,2,8),true,(72411/250000)⟩⟩,
   .regular ⟨.polynomial 21,[165, 2, 193],⟨areaIndex (2,5,8),false,(152677/250000)⟩⟩, .regular ⟨.polynomial 28,[9, 196, 1, 198, 0],⟨areaIndex (1,2,7),true,(1461/15625)⟩⟩,
   .regular ⟨.polynomial 6,[28, 197, 4, 199, 1],⟨areaIndex (2,3,7),true,(137879/1000000)⟩⟩, .regular ⟨.polynomial 23,[218, 29, 4, 11, 189],⟨areaIndex (0,2,5),true,(2647/15625)⟩⟩,
   .regular ⟨.polynomial 24,[0, 197, 5, 15, 169],⟨areaIndex (0,5,8),true,(5193/40000)⟩⟩, .regular ⟨.polynomial 25,[215, 0, 198],⟨areaIndex (0,3,5),true,(12633/40000)⟩⟩,
   .regular ⟨.polynomial 13,[4, 210, 3],⟨areaIndex (1,2,3),true,(324383/1000000)⟩⟩, .regular ⟨.polynomial 29,[5, 14, 202],⟨areaIndex (1,2,8),true,(57929/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(57929/200000)⟩, ⟨areaIndex (1,2,3),true,(324383/1000000)⟩, ⟨areaIndex (0,3,5),true,(12633/40000)⟩,
   ⟨areaIndex (0,5,8),true,(5193/40000)⟩, ⟨areaIndex (0,2,5),true,(2647/15625)⟩, ⟨areaIndex (2,3,7),true,(137879/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(1461/15625)⟩, ⟨areaIndex (2,5,8),false,(152677/250000)⟩, ⟨areaIndex (1,2,8),true,(72411/250000)⟩,
   ⟨areaIndex (0,3,5),true,(315823/1000000)⟩, ⟨areaIndex (2,3,8),true,(50823/250000)⟩, ⟨areaIndex (2,4,7),true,(125051/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 17,[1],⟨areaIndex (1,2,5),true,(324383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[197, 202, 4, 219, 170, 213, 15],⟨areaIndex (1,7,8),true,(51571/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[175, 203, 21, 12, 6, 4],⟨areaIndex (0,5,8),true,(64913/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[176, 204, 22, 13, 2, 216],⟨areaIndex (1,5,8),true,(249061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[196, 21, 209, 15, 177, 206],⟨areaIndex (3,5,7),false,(13457/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[12, 30, 208, 210, 4, 5],⟨areaIndex (1,2,7),true,(18701/200000)⟩⟩,
   .regular ⟨.polynomial 20,[224, 3, 207],⟨areaIndex (0,3,5),true,(157913/500000)⟩⟩, .regular ⟨.polynomial 30,[1, 219, 12],⟨areaIndex (1,2,3),true,(10137/31250)⟩⟩,
   .regular ⟨.polynomial 27,[2, 6, 211],⟨areaIndex (1,2,8),true,(289647/1000000)⟩⟩, .regular ⟨.polynomial 23,[232, 43, 2, 8, 203],⟨areaIndex (0,2,5),true,(169411/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[0, 211, 3, 29, 183],⟨areaIndex (0,5,8),true,(129827/1000000)⟩⟩, .regular ⟨.polynomial 9,[22, 212, 210, 45, 214, 213, 6],⟨areaIndex (2,4,8),true,(25437/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(25437/200000)⟩, ⟨areaIndex (0,5,8),true,(129827/1000000)⟩, ⟨areaIndex (0,2,5),true,(169411/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(289647/1000000)⟩, ⟨areaIndex (1,2,3),true,(10137/31250)⟩, ⟨areaIndex (0,3,5),true,(157913/500000)⟩,
   ⟨areaIndex (1,2,7),true,(18701/200000)⟩, ⟨areaIndex (3,5,7),false,(13457/20000)⟩, ⟨areaIndex (1,5,8),true,(249061/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(64913/500000)⟩, ⟨areaIndex (1,7,8),true,(51571/500000)⟩, ⟨areaIndex (1,2,5),true,(324383/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 25,[230, 1, 213],⟨areaIndex (0,3,5),true,(315827/1000000)⟩⟩, .regular ⟨.polynomial 17,[5],⟨areaIndex (1,2,5),true,(10137/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[21, 39, 217, 219, 0, 5],⟨areaIndex (1,2,7),true,(46753/500000)⟩⟩, .regular ⟨.polynomial 27,[0, 13, 218],⟨areaIndex (1,2,8),true,(18103/62500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(18103/62500)⟩, ⟨areaIndex (1,2,7),true,(46753/500000)⟩, ⟨areaIndex (1,2,5),true,(10137/31250)⟩,
   ⟨areaIndex (0,3,5),true,(315827/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(315827/1000000)⟩, ⟨areaIndex (0,5,8),true,(129827/1000000)⟩, ⟨areaIndex (1,2,7),true,(46753/500000)⟩,
   ⟨areaIndex (1,2,8),true,(18103/62500)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(249061/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(125051/1000000)⟩, ⟨areaIndex (2,4,8),true,(25437/200000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hb17 := replay_sound hs hx hr hb16 steps16_checked
  have hb18 := replay_sound hs hx hr hb17 steps17_checked
  have hsub : exported.all (state17.contains) = true := by decide +kernel
  intro e he
  exact hb18 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmpStage1
