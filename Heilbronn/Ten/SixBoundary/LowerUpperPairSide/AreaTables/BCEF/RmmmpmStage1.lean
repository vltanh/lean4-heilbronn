module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmmmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((459521/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(420961/500000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(48989/62500)), ((119863/1000000),(561531/1000000)), ((5381/20000),(907/1000)), ((35959/100000),(801157/1000000)), ((316741/500000),(1)), ((119863/1000000),(734931/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,8) true, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(171508730209/200000000000)⟩, ⟨areaIndex (2,3,5),false,(957264547/1000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩,
   ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(574152859/5000000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (171508730209/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (957264547/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906457837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (4122372391/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (574152859/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .six 0 1 2 3 5 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .six 1 3 2 4 5 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 1 3 2 5 7 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 2 5 0 3 4 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .affine (0,2,4,7)

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (1,2,3,7)

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (2,3,4,8)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (2,4,5,7)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (2,5,7,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def terms11 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation13 : Relation := .fan (0,2,4) 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .fan (2,3,4) 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (2,4,5) 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 7 2 3 4 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 4 0 3 7 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,3,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def terms21 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .fan (1,2,3) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,2,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 4 8 1 2 3 5

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,3,4,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 5 1 3 4 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,2,4,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   clause11_holds S hs,
   clause12_holds S hs,
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   clause21_holds S hs,
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[20, 14, 19, 16, 0],⟨areaIndex (2,3,7),true,(105521/1000000)⟩⟩, .regular ⟨.polynomial 1,[38, 23, 32, 28, 7],⟨areaIndex (2,3,8),true,(109753/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 43, 15, 42, 0, 40, 3],⟨areaIndex (0,1,8),true,(101013/1000000)⟩⟩, .regular ⟨.polynomial 3,[20, 26, 17, 28, 19, 27, 7],⟨areaIndex (4,5,7),true,(15599/100000)⟩⟩,
   .regular ⟨.polynomial 4,[18, 26, 16, 28, 17, 27, 8],⟨areaIndex (5,7,8),true,(26213/200000)⟩⟩, .regular ⟨.polynomial 5,[39, 19, 15, 41, 37, 22, 6],⟨areaIndex (0,4,7),true,(119577/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[41, 0, 22],⟨areaIndex (0,2,4),true,(305577/1000000)⟩⟩, .regular ⟨.polynomial 7,[33, 30, 6],⟨areaIndex (1,2,3),true,(291521/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 23, 17],⟨areaIndex (2,3,4),true,(295753/1000000)⟩⟩, .regular ⟨.polynomial 9,[25, 23, 5],⟨areaIndex (2,4,5),true,(34199/100000)⟩⟩,
   .regular ⟨.polynomial 10,[24, 22, 5],⟨areaIndex (2,5,8),true,(63413/200000)⟩⟩, .regular ⟨.polynomial 11,[22],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,5,8),true,(63413/200000)⟩, ⟨areaIndex (2,4,5),true,(34199/100000)⟩,
   ⟨areaIndex (2,3,4),true,(295753/1000000)⟩, ⟨areaIndex (1,2,3),true,(291521/1000000)⟩, ⟨areaIndex (0,2,4),true,(305577/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(119577/1000000)⟩, ⟨areaIndex (5,7,8),true,(26213/200000)⟩, ⟨areaIndex (4,5,7),true,(15599/100000)⟩,
   ⟨areaIndex (0,1,8),true,(101013/1000000)⟩, ⟨areaIndex (2,3,8),true,(109753/1000000)⟩, ⟨areaIndex (2,3,7),true,(105521/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[3],⟨areaIndex (2,4,5),false,(704247/1000000)⟩⟩, .regular ⟨.polynomial 12,[3],⟨areaIndex (2,3,4),false,(65801/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[20, 36, 45, 11, 55, 19],⟨areaIndex (0,2,8),false,(169807/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[21, 37, 46, 12, 52, 7],⟨areaIndex (2,3,8),true,(22233/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[21, 15, 48, 51, 46, 6, 27],⟨areaIndex (4,5,7),true,(170997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,3, false⟩,[2, 29, 45, 52, 54, 1],⟨areaIndex (2,3,7),true,(110243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[22, 0, 41, 44, 57, 11, 52],⟨areaIndex (0,4,7),true,(16713/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[6, 2, 33, 35, 24, 53, 52],⟨areaIndex (0,3,7),false,(627971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[7, 3, 34, 36, 11, 39],⟨areaIndex (2,3,7),true,(65351/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[8, 4, 35, 37, 9, 32],⟨areaIndex (3,5,7),false,(65517/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[0, 17, 29, 30, 41, 1],⟨areaIndex (2,3,8),true,(14633/125000)⟩⟩, .regular ⟨.polynomial 13,[58, 4, 39],⟨areaIndex (0,2,4),true,(39963/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(39963/125000)⟩, ⟨areaIndex (2,3,8),true,(14633/125000)⟩, ⟨areaIndex (3,5,7),false,(65517/100000)⟩,
   ⟨areaIndex (2,3,7),true,(65351/500000)⟩, ⟨areaIndex (0,3,7),false,(627971/1000000)⟩, ⟨areaIndex (0,4,7),true,(16713/125000)⟩,
   ⟨areaIndex (2,3,7),true,(110243/1000000)⟩, ⟨areaIndex (4,5,7),true,(170997/1000000)⟩, ⟨areaIndex (2,3,8),true,(22233/200000)⟩,
   ⟨areaIndex (0,2,8),false,(169807/250000)⟩, ⟨areaIndex (2,3,4),false,(65801/100000)⟩, ⟨areaIndex (2,4,5),false,(704247/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 14,[1, 39, 33],⟨areaIndex (2,3,4),true,(37883/125000)⟩⟩, .regular ⟨.polynomial 15,[41, 39, 8],⟨areaIndex (2,4,5),true,(356997/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[1, 40, 45, 42, 13],⟨areaIndex (2,3,7),true,(32917/250000)⟩⟩, .regular ⟨.polynomial 16,[64, 34, 58, 0, 7],⟨areaIndex (2,3,8),true,(61139/500000)⟩⟩,
   .regular ⟨.polynomial 17,[64, 39, 58, 47, 15],⟨areaIndex (0,3,5),true,(12991/125000)⟩⟩, .regular ⟨.polynomial 18,[4, 58, 40, 64, 3, 61, 17],⟨areaIndex (0,4,7),true,(6017/40000)⟩⟩,
   .regular ⟨.polynomial 4,[44, 52, 42, 54, 19, 53, 34],⟨areaIndex (5,7,8),true,(68083/500000)⟩⟩, .regular ⟨.polynomial 19,[63, 46, 38, 7, 62, 47, 17],⟨areaIndex (0,7,8),true,(48881/500000)⟩⟩,
   .regular ⟨.polynomial 6,[67, 2, 48],⟨areaIndex (0,2,4),true,(13457/40000)⟩⟩, .regular ⟨.polynomial 20,[64, 1, 40],⟨areaIndex (0,3,7),true,(141881/500000)⟩⟩,
   .regular ⟨.polynomial 7,[60, 57, 7],⟨areaIndex (1,2,3),true,(79417/250000)⟩⟩, .regular ⟨.polynomial 8,[7, 50, 44],⟨areaIndex (2,3,4),true,(154139/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(154139/500000)⟩, ⟨areaIndex (1,2,3),true,(79417/250000)⟩, ⟨areaIndex (0,3,7),true,(141881/500000)⟩,
   ⟨areaIndex (0,2,4),true,(13457/40000)⟩, ⟨areaIndex (0,7,8),true,(48881/500000)⟩, ⟨areaIndex (5,7,8),true,(68083/500000)⟩,
   ⟨areaIndex (0,4,7),true,(6017/40000)⟩, ⟨areaIndex (0,3,5),true,(12991/125000)⟩, ⟨areaIndex (2,3,8),true,(61139/500000)⟩,
   ⟨areaIndex (2,3,7),true,(32917/250000)⟩, ⟨areaIndex (2,4,5),true,(356997/1000000)⟩, ⟨areaIndex (2,3,4),true,(37883/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 10,[50, 48, 5],⟨areaIndex (2,5,8),true,(161083/500000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (1,2,5),true,(79417/250000)⟩⟩,
   .regular ⟨.polynomial 12,[2],⟨areaIndex (2,4,5),false,(345861/500000)⟩⟩, .regular ⟨.polynomial 12,[13],⟨areaIndex (2,3,4),false,(643003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[45, 13, 6, 75, 70, 14, 51],⟨areaIndex (4,5,7),true,(17711/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[2, 0, 55, 57, 46, 75, 12],⟨areaIndex (0,3,7),false,(124349/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[3, 1, 56, 58, 6, 61],⟨areaIndex (2,3,7),true,(134753/1000000)⟩⟩, .regular ⟨.polynomial 22,[69, 66, 0],⟨areaIndex (1,2,3),true,(320753/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[60, 58, 3],⟨areaIndex (2,4,5),true,(36311/100000)⟩⟩, .regular ⟨.polynomial 16,[82, 52, 76, 2, 3],⟨areaIndex (2,3,8),true,(30991/250000)⟩⟩,
   .regular ⟨.polynomial 23,[84, 65, 17, 8, 48],⟨areaIndex (0,2,5),true,(3941/40000)⟩⟩, .regular ⟨.polynomial 17,[0, 58, 77, 66, 8],⟨areaIndex (0,3,5),true,(13319/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(13319/125000)⟩, ⟨areaIndex (0,2,5),true,(3941/40000)⟩, ⟨areaIndex (2,3,8),true,(30991/250000)⟩,
   ⟨areaIndex (2,4,5),true,(36311/100000)⟩, ⟨areaIndex (1,2,3),true,(320753/1000000)⟩, ⟨areaIndex (2,3,7),true,(134753/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(124349/200000)⟩, ⟨areaIndex (4,5,7),true,(17711/100000)⟩, ⟨areaIndex (2,3,4),false,(643003/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(345861/500000)⟩, ⟨areaIndex (1,2,5),true,(79417/250000)⟩, ⟨areaIndex (2,5,8),true,(161083/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 4,[62, 70, 60, 72, 11, 71, 52],⟨areaIndex (5,7,8),true,(2737/20000)⟩⟩, .regular ⟨.polynomial 19,[15, 64, 56, 16, 80, 65, 9],⟨areaIndex (0,7,8),true,(2063/20000)⟩⟩,
   .regular ⟨.polynomial 5,[84, 64, 60, 3, 16, 5, 38],⟨areaIndex (0,4,7),true,(155683/1000000)⟩⟩, .regular ⟨.polynomial 6,[86, 0, 67],⟨areaIndex (0,2,4),true,(341683/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[83, 2, 59],⟨areaIndex (0,3,7),true,(5783/20000)⟩⟩, .regular ⟨.polynomial 8,[7, 68, 62],⟨areaIndex (2,3,4),true,(77491/250000)⟩⟩,
   .regular ⟨.polynomial 10,[68, 66, 5],⟨areaIndex (2,5,8),true,(6457/20000)⟩⟩, .regular ⟨.polynomial 21,[11],⟨areaIndex (1,2,5),true,(320753/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[2],⟨areaIndex (2,4,5),false,(172509/250000)⟩⟩, .regular ⟨.polynomial 12,[12],⟨areaIndex (2,3,4),false,(63689/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[63, 15, 5, 93, 88, 13, 69],⟨areaIndex (4,5,7),true,(180691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[2, 0, 73, 75, 64, 93, 11],⟨areaIndex (0,3,7),false,(124147/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(124147/200000)⟩, ⟨areaIndex (4,5,7),true,(180691/1000000)⟩, ⟨areaIndex (2,3,4),false,(63689/100000)⟩,
   ⟨areaIndex (2,4,5),false,(172509/250000)⟩, ⟨areaIndex (1,2,5),true,(320753/1000000)⟩, ⟨areaIndex (2,5,8),true,(6457/20000)⟩,
   ⟨areaIndex (2,3,4),true,(77491/250000)⟩, ⟨areaIndex (0,3,7),true,(5783/20000)⟩, ⟨areaIndex (0,2,4),true,(341683/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(155683/1000000)⟩, ⟨areaIndex (0,7,8),true,(2063/20000)⟩, ⟨areaIndex (5,7,8),true,(2737/20000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[3, 1, 74, 76, 6, 79],⟨areaIndex (2,3,7),true,(135309/1000000)⟩⟩, .regular ⟨.polynomial 22,[87, 84, 0],⟨areaIndex (1,2,3),true,(321309/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[78, 76, 3],⟨areaIndex (2,4,5),true,(366691/1000000)⟩⟩, .regular ⟨.polynomial 16,[100, 70, 94, 2, 3],⟨areaIndex (2,3,8),true,(124249/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[102, 83, 16, 8, 66],⟨areaIndex (0,2,5),true,(49849/500000)⟩⟩, .regular ⟨.polynomial 17,[0, 76, 95, 84, 8],⟨areaIndex (0,3,5),true,(106971/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[80, 88, 78, 90, 11, 89, 70],⟨areaIndex (5,7,8),true,(136941/1000000)⟩⟩, .regular ⟨.polynomial 19,[14, 82, 74, 15, 98, 83, 9],⟨areaIndex (0,7,8),true,(21139/200000)⟩⟩,
   .regular ⟨.polynomial 5,[102, 82, 78, 3, 15, 5, 56],⟨areaIndex (0,4,7),true,(79671/500000)⟩⟩, .regular ⟨.polynomial 6,[104, 0, 85],⟨areaIndex (0,2,4),true,(172671/500000)⟩⟩,
   .regular ⟨.polynomial 20,[101, 2, 77],⟨areaIndex (0,3,7),true,(58339/200000)⟩⟩, .regular ⟨.polynomial 8,[7, 86, 80],⟨areaIndex (2,3,4),true,(310249/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(310249/1000000)⟩, ⟨areaIndex (0,3,7),true,(58339/200000)⟩, ⟨areaIndex (0,2,4),true,(172671/500000)⟩,
   ⟨areaIndex (0,4,7),true,(79671/500000)⟩, ⟨areaIndex (0,7,8),true,(21139/200000)⟩, ⟨areaIndex (5,7,8),true,(136941/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(106971/1000000)⟩, ⟨areaIndex (0,2,5),true,(49849/500000)⟩, ⟨areaIndex (2,3,8),true,(124249/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(366691/1000000)⟩, ⟨areaIndex (1,2,3),true,(321309/1000000)⟩, ⟨areaIndex (2,3,7),true,(135309/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 10,[86, 84, 5],⟨areaIndex (2,5,8),true,(322941/1000000)⟩⟩, .regular ⟨.polynomial 21,[11],⟨areaIndex (1,2,5),true,(321309/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[2],⟨areaIndex (2,4,5),false,(689751/1000000)⟩⟩, .regular ⟨.polynomial 12,[12],⟨areaIndex (2,3,4),false,(633309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[81, 15, 5, 111, 106, 13, 87],⟨areaIndex (4,5,7),true,(45659/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[2, 0, 91, 93, 82, 111, 11],⟨areaIndex (0,3,7),false,(620567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[3, 1, 92, 94, 6, 97],⟨areaIndex (2,3,7),true,(33851/250000)⟩⟩, .regular ⟨.polynomial 22,[105, 102, 0],⟨areaIndex (1,2,3),true,(80351/250000)⟩⟩,
   .regular ⟨.polynomial 15,[96, 94, 3],⟨areaIndex (2,4,5),true,(92159/250000)⟩⟩, .regular ⟨.polynomial 16,[118, 88, 112, 2, 3],⟨areaIndex (2,3,8),true,(15537/125000)⟩⟩,
   .regular ⟨.polynomial 23,[120, 101, 16, 8, 84],⟨areaIndex (0,2,5),true,(49947/500000)⟩⟩, .regular ⟨.polynomial 17,[0, 94, 113, 102, 8],⟨areaIndex (0,3,5),true,(107041/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(107041/1000000)⟩, ⟨areaIndex (0,2,5),true,(49947/500000)⟩, ⟨areaIndex (2,3,8),true,(15537/125000)⟩,
   ⟨areaIndex (2,4,5),true,(92159/250000)⟩, ⟨areaIndex (1,2,3),true,(80351/250000)⟩, ⟨areaIndex (2,3,7),true,(33851/250000)⟩,
   ⟨areaIndex (0,3,7),false,(620567/1000000)⟩, ⟨areaIndex (4,5,7),true,(45659/250000)⟩, ⟨areaIndex (2,3,4),false,(633309/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(689751/1000000)⟩, ⟨areaIndex (1,2,5),true,(321309/1000000)⟩, ⟨areaIndex (2,5,8),true,(322941/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 4,[98, 106, 96, 108, 11, 107, 88],⟨areaIndex (5,7,8),true,(68477/500000)⟩⟩, .regular ⟨.polynomial 19,[14, 100, 92, 15, 116, 101, 9],⟨areaIndex (0,7,8),true,(26801/250000)⟩⟩,
   .regular ⟨.polynomial 5,[120, 100, 96, 3, 15, 5, 74],⟨areaIndex (0,4,7),true,(161057/1000000)⟩⟩, .regular ⟨.polynomial 6,[122, 0, 103],⟨areaIndex (0,2,4),true,(347057/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[119, 2, 95],⟨areaIndex (0,3,7),true,(73301/250000)⟩⟩, .regular ⟨.polynomial 8,[7, 104, 98],⟨areaIndex (2,3,4),true,(38787/125000)⟩⟩,
   .regular ⟨.polynomial 10,[104, 102, 5],⟨areaIndex (2,5,8),true,(161477/500000)⟩⟩, .regular ⟨.polynomial 21,[11],⟨areaIndex (1,2,5),true,(80351/250000)⟩⟩,
   .regular ⟨.polynomial 12,[2],⟨areaIndex (2,4,5),false,(86213/125000)⟩⟩, .regular ⟨.polynomial 12,[12],⟨areaIndex (2,3,4),false,(157841/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[99, 15, 5, 129, 124, 13, 105],⟨areaIndex (4,5,7),true,(9187/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[2, 0, 109, 111, 100, 129, 11],⟨areaIndex (0,3,7),false,(620539/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(620539/1000000)⟩, ⟨areaIndex (4,5,7),true,(9187/50000)⟩, ⟨areaIndex (2,3,4),false,(157841/250000)⟩,
   ⟨areaIndex (2,4,5),false,(86213/125000)⟩, ⟨areaIndex (1,2,5),true,(80351/250000)⟩, ⟨areaIndex (2,5,8),true,(161477/500000)⟩,
   ⟨areaIndex (2,3,4),true,(38787/125000)⟩, ⟨areaIndex (0,3,7),true,(73301/250000)⟩, ⟨areaIndex (0,2,4),true,(347057/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(161057/1000000)⟩, ⟨areaIndex (0,7,8),true,(26801/250000)⟩, ⟨areaIndex (5,7,8),true,(68477/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[3, 1, 110, 112, 6, 115],⟨areaIndex (2,3,7),true,(135419/1000000)⟩⟩, .regular ⟨.polynomial 22,[123, 120, 0],⟨areaIndex (1,2,3),true,(321419/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[114, 112, 3],⟨areaIndex (2,4,5),true,(18487/50000)⟩⟩, .regular ⟨.polynomial 16,[136, 106, 130, 2, 3],⟨areaIndex (2,3,8),true,(7769/62500)⟩⟩,
   .regular ⟨.polynomial 23,[138, 119, 16, 8, 102],⟨areaIndex (0,2,5),true,(99927/1000000)⟩⟩, .regular ⟨.polynomial 17,[0, 112, 131, 120, 8],⟨areaIndex (0,3,5),true,(107053/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[116, 124, 114, 126, 11, 125, 106],⟨areaIndex (5,7,8),true,(27391/200000)⟩⟩, .regular ⟨.polynomial 19,[14, 118, 110, 15, 134, 119, 9],⟨areaIndex (0,7,8),true,(108009/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[138, 118, 114, 3, 15, 5, 92],⟨areaIndex (0,4,7),true,(162037/1000000)⟩⟩, .regular ⟨.polynomial 6,[140, 0, 121],⟨areaIndex (0,2,4),true,(348037/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[137, 2, 113],⟨areaIndex (0,3,7),true,(294009/1000000)⟩⟩, .regular ⟨.polynomial 8,[7, 122, 116],⟨areaIndex (2,3,4),true,(9697/31250)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(9697/31250)⟩, ⟨areaIndex (0,3,7),true,(294009/1000000)⟩, ⟨areaIndex (0,2,4),true,(348037/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(162037/1000000)⟩, ⟨areaIndex (0,7,8),true,(108009/1000000)⟩, ⟨areaIndex (5,7,8),true,(27391/200000)⟩,
   ⟨areaIndex (0,3,5),true,(107053/1000000)⟩, ⟨areaIndex (0,2,5),true,(99927/1000000)⟩, ⟨areaIndex (2,3,8),true,(7769/62500)⟩,
   ⟨areaIndex (2,4,5),true,(18487/50000)⟩, ⟨areaIndex (1,2,3),true,(321419/1000000)⟩, ⟨areaIndex (2,3,7),true,(135419/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 10,[122, 120, 5],⟨areaIndex (2,5,8),true,(64591/200000)⟩⟩, .regular ⟨.polynomial 21,[11],⟨areaIndex (1,2,5),true,(321419/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[2],⟨areaIndex (2,4,5),false,(21553/31250)⟩⟩, .regular ⟨.polynomial 12,[12],⟨areaIndex (2,3,4),false,(31513/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[117, 15, 5, 147, 142, 13, 123],⟨areaIndex (4,5,7),true,(184353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[2, 0, 127, 129, 118, 147, 11],⟨areaIndex (0,3,7),false,(310267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[3, 1, 128, 130, 6, 133],⟨areaIndex (2,3,7),true,(67711/500000)⟩⟩, .regular ⟨.polynomial 22,[141, 138, 0],⟨areaIndex (1,2,3),true,(160711/500000)⟩⟩,
   .regular ⟨.polynomial 15,[132, 130, 3],⟨areaIndex (2,4,5),true,(370353/1000000)⟩⟩, .regular ⟨.polynomial 16,[154, 124, 148, 2, 3],⟨areaIndex (2,3,8),true,(62153/500000)⟩⟩,
   .regular ⟨.polynomial 23,[156, 137, 16, 8, 120],⟨areaIndex (0,2,5),true,(99933/1000000)⟩⟩, .regular ⟨.polynomial 17,[0, 130, 149, 138, 8],⟨areaIndex (0,3,5),true,(21411/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(21411/200000)⟩, ⟨areaIndex (0,2,5),true,(99933/1000000)⟩, ⟨areaIndex (2,3,8),true,(62153/500000)⟩,
   ⟨areaIndex (2,4,5),true,(370353/1000000)⟩, ⟨areaIndex (1,2,3),true,(160711/500000)⟩, ⟨areaIndex (2,3,7),true,(67711/500000)⟩,
   ⟨areaIndex (0,3,7),false,(310267/500000)⟩, ⟨areaIndex (4,5,7),true,(184353/1000000)⟩, ⟨areaIndex (2,3,4),false,(31513/50000)⟩,
   ⟨areaIndex (2,4,5),false,(21553/31250)⟩, ⟨areaIndex (1,2,5),true,(321419/1000000)⟩, ⟨areaIndex (2,5,8),true,(64591/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 4,[134, 142, 132, 144, 11, 143, 124],⟨areaIndex (5,7,8),true,(34239/250000)⟩⟩, .regular ⟨.polynomial 19,[14, 136, 128, 15, 152, 137, 9],⟨areaIndex (0,7,8),true,(54231/500000)⟩⟩,
   .regular ⟨.polynomial 5,[156, 136, 132, 3, 15, 5, 110],⟨areaIndex (0,4,7),true,(81283/500000)⟩⟩, .regular ⟨.polynomial 6,[158, 0, 139],⟨areaIndex (0,2,4),true,(174283/500000)⟩⟩,
   .regular ⟨.polynomial 20,[155, 2, 131],⟨areaIndex (0,3,7),true,(147231/500000)⟩⟩, .regular ⟨.polynomial 8,[7, 140, 134],⟨areaIndex (2,3,4),true,(155153/500000)⟩⟩,
   .regular ⟨.polynomial 10,[140, 138, 5],⟨areaIndex (2,5,8),true,(80739/250000)⟩⟩, .regular ⟨.polynomial 21,[11],⟨areaIndex (1,2,5),true,(160711/500000)⟩⟩,
   .regular ⟨.polynomial 12,[2],⟨areaIndex (2,4,5),false,(344847/500000)⟩⟩, .regular ⟨.polynomial 12,[12],⟨areaIndex (2,3,4),false,(629647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[135, 15, 5, 165, 160, 13, 141],⟨areaIndex (4,5,7),true,(184697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[119, 139, 4, 13, 3, 155],⟨areaIndex (1,5,8),true,(248757/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(248757/1000000)⟩, ⟨areaIndex (4,5,7),true,(184697/1000000)⟩, ⟨areaIndex (2,3,4),false,(629647/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(344847/500000)⟩, ⟨areaIndex (1,2,5),true,(160711/500000)⟩, ⟨areaIndex (2,5,8),true,(80739/250000)⟩,
   ⟨areaIndex (2,3,4),true,(155153/500000)⟩, ⟨areaIndex (0,3,7),true,(147231/500000)⟩, ⟨areaIndex (0,2,4),true,(174283/500000)⟩,
   ⟨areaIndex (0,4,7),true,(81283/500000)⟩, ⟨areaIndex (0,7,8),true,(54231/500000)⟩, ⟨areaIndex (5,7,8),true,(34239/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[3, 1, 146, 148, 6, 151],⟨areaIndex (2,3,7),true,(135423/1000000)⟩⟩, .regular ⟨.polynomial 22,[159, 156, 0],⟨areaIndex (1,2,3),true,(321423/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[150, 148, 3],⟨areaIndex (2,4,5),true,(370697/1000000)⟩⟩, .regular ⟨.polynomial 23,[173, 154, 15, 7, 137],⟨areaIndex (0,2,5),true,(49967/500000)⟩⟩,
   .regular ⟨.polynomial 19,[11, 151, 143, 12, 167, 152, 6],⟨areaIndex (0,7,8),true,(13589/125000)⟩⟩, .regular ⟨.polynomial 5,[171, 151, 147, 1, 12, 2, 125],⟨areaIndex (0,4,7),true,(162863/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[173, 0, 154],⟨areaIndex (0,2,4),true,(348863/1000000)⟩⟩, .regular ⟨.polynomial 24,[174, 2, 151],⟨areaIndex (0,2,8),true,(36839/125000)⟩⟩,
   .regular ⟨.polynomial 20,[171, 3, 147],⟨areaIndex (0,3,7),true,(36839/125000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (1,2,5),true,(321423/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[7],⟨areaIndex (2,3,4),false,(629303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[148, 10, 2, 178, 173, 8, 154],⟨areaIndex (4,5,7),true,(184889/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(184889/1000000)⟩, ⟨areaIndex (2,3,4),false,(629303/1000000)⟩, ⟨areaIndex (1,2,5),true,(321423/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(36839/125000)⟩, ⟨areaIndex (0,2,8),true,(36839/125000)⟩, ⟨areaIndex (0,2,4),true,(348863/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(162863/1000000)⟩, ⟨areaIndex (0,7,8),true,(13589/125000)⟩, ⟨areaIndex (0,2,5),true,(49967/500000)⟩,
   ⟨areaIndex (2,4,5),true,(370697/1000000)⟩, ⟨areaIndex (1,2,3),true,(321423/1000000)⟩, ⟨areaIndex (2,3,7),true,(135423/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[149, 26, 175, 4, 174, 9, 155],⟨areaIndex (4,5,8),true,(30499/250000)⟩⟩, .regular ⟨.polynomial 15,[161, 159, 1],⟨areaIndex (2,4,5),true,(370889/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 161, 153, 7, 177, 162, 3],⟨areaIndex (0,7,8),true,(27213/250000)⟩⟩, .regular ⟨.polynomial 25,[13, 2, 171, 162, 5, 156, 135],⟨areaIndex (1,4,8),true,(138333/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[179, 1, 155],⟨areaIndex (0,3,7),true,(73713/250000)⟩⟩, .regular ⟨.polynomial 26,[171, 1, 158],⟨areaIndex (1,3,4),true,(324333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[155, 17, 1, 185, 180, 4, 161],⟨areaIndex (4,5,7),true,(46249/250000)⟩⟩, .regular ⟨.polynomial 15,[167, 165, 0],⟨areaIndex (2,4,5),true,(92749/250000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 166, 162, 10, 175, 0, 140],⟨areaIndex (1,4,7),true,(21271/125000)⟩⟩, .regular ⟨.polynomial 28,[179, 0, 169],⟨areaIndex (1,2,4),true,(44521/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(44521/125000)⟩, ⟨areaIndex (1,4,7),true,(21271/125000)⟩, ⟨areaIndex (2,4,5),true,(92749/250000)⟩,
   ⟨areaIndex (4,5,7),true,(46249/250000)⟩, ⟨areaIndex (1,3,4),true,(324333/1000000)⟩, ⟨areaIndex (0,3,7),true,(73713/250000)⟩,
   ⟨areaIndex (1,4,8),true,(138333/1000000)⟩, ⟨areaIndex (0,7,8),true,(27213/250000)⟩, ⟨areaIndex (2,4,5),true,(370889/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(30499/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (1,2,3),true,(321423/1000000)⟩, ⟨areaIndex (1,2,4),true,(44521/125000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,5,8),true,(248757/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(155153/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state12.contains) = true := by decide +kernel
  intro e he
  exact hb13 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmStage1
