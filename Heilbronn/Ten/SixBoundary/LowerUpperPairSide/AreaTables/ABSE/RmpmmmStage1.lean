module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rmpmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((271157/500000),(881577/1000000)), ((813863/1000000),(907/1000)), ((188889/1000000),(761867/1000000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((221891/1000000),(645551/1000000)), ((34853/125000),(318111/500000)), ((152107/250000),(433213/500000)), ((183593/500000),(667539/1000000)), ((352667/500000),(1)), ((119863/1000000),(213/1000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) false, Bracket.fact (0,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (1,3,8) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (0,8,9) false, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(343063872623/500000000000)⟩, ⟨areaIndex (1,5,8),false,(166257306921/200000000000)⟩, ⟨areaIndex (1,4,5),false,(761867/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(305612731023/500000000000)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(813863/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(813863/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (343063872623/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (166257306921/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (761867/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (305612731023/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (813863/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (813863/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨0,2,3,7,8⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,3,5,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 2 0 3 8 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 5 0 3 7 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 7 8 0 1 3 5

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,2,7,8)

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (1,2,3,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,5,7,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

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

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation16 : Relation := .fan (0,1,3) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (0,1,8) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (1,2,3) 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (2,4,5) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,3,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 5 0 1 7 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,1,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[38, 31, 36, 34, 6],⟨areaIndex (0,3,7),true,(1871/15625)⟩⟩, .regular ⟨.polynomial 1,[39, 31, 36, 0, 6],⟨areaIndex (0,2,7),true,(96143/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[42, 26, 41, 28, 3],⟨areaIndex (0,1,3),true,(70889/250000)⟩⟩, .regular ⟨.polynomial 3,[44, 21, 41, 30, 7],⟨areaIndex (0,2,9),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 23, 42, 28, 8],⟨areaIndex (0,3,8),true,(65499/500000)⟩⟩, .regular ⟨.polynomial 5,[31, 24, 29, 26, 9],⟨areaIndex (3,5,8),true,(54531/250000)⟩⟩,
   .regular ⟨.polynomial 6,[46, 19, 38, 32, 8],⟨areaIndex (0,3,5),true,(110699/1000000)⟩⟩, .regular ⟨.polynomial 7,[2, 34, 17, 48, 36, 35, 12],⟨areaIndex (1,2,8),true,(31339/250000)⟩⟩,
   .regular ⟨.polynomial 8,[20, 45, 39, 29, 3, 23, 8],⟨areaIndex (0,3,7),true,(5627/40000)⟩⟩, .regular ⟨.polynomial 9,[35, 40, 2, 32, 49, 21, 17],⟨areaIndex (5,7,8),true,(5739/50000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 41, 24],⟨areaIndex (0,2,8),true,(282143/1000000)⟩⟩, .regular ⟨.polynomial 11,[3, 35, 30],⟨areaIndex (1,2,3),true,(77839/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(77839/250000)⟩, ⟨areaIndex (0,2,8),true,(282143/1000000)⟩, ⟨areaIndex (5,7,8),true,(5739/50000)⟩,
   ⟨areaIndex (0,3,7),true,(5627/40000)⟩, ⟨areaIndex (1,2,8),true,(31339/250000)⟩, ⟨areaIndex (0,3,5),true,(110699/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(54531/250000)⟩, ⟨areaIndex (0,3,8),true,(65499/500000)⟩, ⟨areaIndex (0,2,9),true,(52731/500000)⟩,
   ⟨areaIndex (0,1,3),true,(70889/250000)⟩, ⟨areaIndex (0,2,7),true,(96143/1000000)⟩, ⟨areaIndex (0,3,7),true,(1871/15625)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[27, 26, 2],⟨areaIndex (2,5,8),true,(15039/50000)⟩⟩, .regular ⟨.polynomial 13,[1],⟨areaIndex (1,2,5),true,(77839/250000)⟩⟩,
   .regular ⟨.polynomial 14,[27],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 15,[37],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[23, 35, 11, 5, 48, 33, 29],⟨areaIndex (4,5,8),true,(120357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[23, 31, 48, 15, 10, 38, 11],⟨areaIndex (3,5,7),true,(46917/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[24, 32, 49, 16, 50, 35, 1],⟨areaIndex (4,5,7),true,(125603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[24, 30, 49, 10, 57, 15],⟨areaIndex (0,2,7),true,(100843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[25, 30, 49, 15, 61, 8, 47],⟨areaIndex (1,2,8),true,(42599/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[6, 3, 36, 41, 6],⟨areaIndex (3,5,7),false,(107/200)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[7, 16, 9, 41, 7],⟨areaIndex (2,5,8),false,(148969/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 13, 37, 38, 64, 63, 62],⟨areaIndex (0,1,7),true,(122029/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(122029/1000000)⟩, ⟨areaIndex (2,5,8),false,(148969/250000)⟩, ⟨areaIndex (3,5,7),false,(107/200)⟩,
   ⟨areaIndex (1,2,8),true,(42599/250000)⟩, ⟨areaIndex (0,2,7),true,(100843/1000000)⟩, ⟨areaIndex (4,5,7),true,(125603/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(46917/200000)⟩, ⟨areaIndex (4,5,8),true,(120357/1000000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(77839/250000)⟩, ⟨areaIndex (2,5,8),true,(15039/50000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 16,[0, 15, 49],⟨areaIndex (0,1,3),true,(44463/125000)⟩⟩, .regular ⟨.polynomial 17,[1, 56, 48],⟨areaIndex (0,1,8),true,(308029/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 50, 45],⟨areaIndex (1,2,3),true,(89099/250000)⟩⟩, .regular ⟨.polynomial 19,[43, 42, 8],⟨areaIndex (2,4,5),true,(311603/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[3, 47, 66, 52, 32],⟨areaIndex (0,3,8),true,(70333/500000)⟩⟩, .regular ⟨.polynomial 20,[69, 50, 22, 15, 32],⟨areaIndex (0,2,5),true,(111249/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[0, 43, 62, 51, 14],⟨areaIndex (0,3,5),true,(119327/1000000)⟩⟩, .regular ⟨.polynomial 8,[43, 1, 62, 52, 2, 46, 8],⟨areaIndex (0,3,7),true,(83169/500000)⟩⟩,
   .regular ⟨.polynomial 9,[58, 63, 1, 55, 72, 44, 40],⟨areaIndex (5,7,8),true,(115753/1000000)⟩⟩, .regular ⟨.polynomial 22,[1, 38, 63],⟨areaIndex (3,7,9),false,(527799/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[7],⟨areaIndex (1,2,5),true,(89099/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[42, 55, 3, 15, 67, 7, 48],⟨areaIndex (4,5,7),true,(66913/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(66913/500000)⟩, ⟨areaIndex (1,2,5),true,(89099/250000)⟩, ⟨areaIndex (3,7,9),false,(527799/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(115753/1000000)⟩, ⟨areaIndex (0,3,7),true,(83169/500000)⟩, ⟨areaIndex (0,3,5),true,(119327/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(111249/1000000)⟩, ⟨areaIndex (0,3,8),true,(70333/500000)⟩, ⟨areaIndex (2,4,5),true,(311603/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(89099/250000)⟩, ⟨areaIndex (0,1,8),true,(308029/1000000)⟩, ⟨areaIndex (0,1,3),true,(44463/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[42, 50, 67, 16, 5, 57, 30],⟨areaIndex (3,5,7),true,(120651/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[42, 47, 66, 8, 78, 10, 64],⟨areaIndex (1,2,8),true,(4659/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[23, 1, 53, 58, 76, 8],⟨areaIndex (0,2,7),true,(5269/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[16, 6, 53, 54, 80, 79, 13],⟨areaIndex (0,1,7),true,(791/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[6, 49, 50, 52, 8, 73],⟨areaIndex (0,3,8),true,(75797/500000)⟩⟩, .regular ⟨.polynomial 17,[1, 72, 64],⟨areaIndex (0,1,8),true,(3907/12500)⟩⟩,
   .regular ⟨.polynomial 18,[4, 66, 61],⟨areaIndex (1,2,3),true,(9309/25000)⟩⟩, .regular ⟨.polynomial 19,[59, 58, 7],⟨areaIndex (2,4,5),true,(159913/500000)⟩⟩,
   .regular ⟨.polynomial 20,[84, 65, 13, 9, 47],⟨areaIndex (0,2,5),true,(11939/100000)⟩⟩, .regular ⟨.polynomial 21,[0, 58, 77, 66, 29],⟨areaIndex (0,3,5),true,(120377/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[58, 1, 77, 67, 5, 61, 23],⟨areaIndex (0,3,7),true,(33863/200000)⟩⟩, .regular ⟨.polynomial 9,[73, 78, 1, 70, 87, 59, 55],⟨areaIndex (5,7,8),true,(115871/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(115871/1000000)⟩, ⟨areaIndex (0,3,7),true,(33863/200000)⟩, ⟨areaIndex (0,3,5),true,(120377/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(11939/100000)⟩, ⟨areaIndex (2,4,5),true,(159913/500000)⟩, ⟨areaIndex (1,2,3),true,(9309/25000)⟩,
   ⟨areaIndex (0,1,8),true,(3907/12500)⟩, ⟨areaIndex (0,3,8),true,(75797/500000)⟩, ⟨areaIndex (0,1,7),true,(791/6250)⟩,
   ⟨areaIndex (0,2,7),true,(5269/50000)⟩, ⟨areaIndex (1,2,8),true,(4659/25000)⟩, ⟨areaIndex (3,5,7),true,(120651/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 22,[1, 53, 78],⟨areaIndex (3,7,9),false,(262411/500000)⟩⟩, .regular ⟨.polynomial 13,[6],⟨areaIndex (1,2,5),true,(9309/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[57, 70, 3, 11, 82, 6, 63],⟨areaIndex (4,5,7),true,(3403/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[57, 65, 82, 12, 5, 72, 45],⟨areaIndex (3,5,7),true,(48549/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[57, 62, 81, 11, 93, 9, 79],⟨areaIndex (1,2,8),true,(96009/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[38, 1, 68, 73, 91, 8],⟨areaIndex (0,2,7),true,(21577/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[31, 6, 68, 69, 95, 94, 12],⟨areaIndex (0,1,7),true,(127267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[6, 64, 65, 67, 8, 88],⟨areaIndex (0,3,8),true,(152981/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 87, 79],⟨areaIndex (0,1,8),true,(313267/1000000)⟩⟩, .regular ⟨.polynomial 18,[4, 81, 76],⟨areaIndex (1,2,3),true,(189009/500000)⟩⟩,
   .regular ⟨.polynomial 19,[74, 73, 7],⟨areaIndex (2,4,5),true,(8053/25000)⟩⟩, .regular ⟨.polynomial 20,[99, 80, 13, 9, 62],⟨areaIndex (0,2,5),true,(121709/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(121709/1000000)⟩, ⟨areaIndex (2,4,5),true,(8053/25000)⟩, ⟨areaIndex (1,2,3),true,(189009/500000)⟩,
   ⟨areaIndex (0,1,8),true,(313267/1000000)⟩, ⟨areaIndex (0,3,8),true,(152981/1000000)⟩, ⟨areaIndex (0,1,7),true,(127267/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(21577/200000)⟩, ⟨areaIndex (1,2,8),true,(96009/500000)⟩, ⟨areaIndex (3,5,7),true,(48549/200000)⟩,
   ⟨areaIndex (4,5,7),true,(3403/25000)⟩, ⟨areaIndex (1,2,5),true,(9309/25000)⟩, ⟨areaIndex (3,7,9),false,(262411/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 21,[0, 73, 92, 81, 44],⟨areaIndex (0,3,5),true,(120677/1000000)⟩⟩, .regular ⟨.polynomial 8,[73, 1, 92, 82, 5, 76, 38],⟨areaIndex (0,3,7),true,(169893/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[88, 93, 1, 85, 102, 74, 70],⟨areaIndex (5,7,8),true,(23181/200000)⟩⟩, .regular ⟨.polynomial 22,[1, 68, 93],⟨areaIndex (3,7,9),false,(131061/250000)⟩⟩,
   .regular ⟨.polynomial 13,[6],⟨areaIndex (1,2,5),true,(189009/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[72, 85, 3, 11, 97, 6, 78],⟨areaIndex (4,5,7),true,(27341/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[72, 80, 97, 12, 5, 87, 60],⟨areaIndex (3,5,7),true,(243347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[72, 77, 96, 11, 108, 9, 94],⟨areaIndex (1,2,8),true,(24253/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[53, 1, 83, 88, 106, 8],⟨areaIndex (0,2,7),true,(54299/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[46, 6, 83, 84, 110, 109, 12],⟨areaIndex (0,1,7),true,(127377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[6, 79, 80, 82, 8, 103],⟨areaIndex (0,3,8),true,(153253/1000000)⟩⟩, .regular ⟨.polynomial 17,[1, 102, 94],⟨areaIndex (0,1,8),true,(313377/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(313377/1000000)⟩, ⟨areaIndex (0,3,8),true,(153253/1000000)⟩, ⟨areaIndex (0,1,7),true,(127377/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(54299/500000)⟩, ⟨areaIndex (1,2,8),true,(24253/125000)⟩, ⟨areaIndex (3,5,7),true,(243347/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(27341/200000)⟩, ⟨areaIndex (1,2,5),true,(189009/500000)⟩, ⟨areaIndex (3,7,9),false,(131061/250000)⟩,
   ⟨areaIndex (5,7,8),true,(23181/200000)⟩, ⟨areaIndex (0,3,7),true,(169893/1000000)⟩, ⟨areaIndex (0,3,5),true,(120677/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 18,[4, 96, 91],⟨areaIndex (1,2,3),true,(47503/125000)⟩⟩, .regular ⟨.polynomial 19,[89, 88, 7],⟨areaIndex (2,4,5),true,(64541/200000)⟩⟩,
   .regular ⟨.polynomial 20,[114, 95, 13, 9, 77],⟨areaIndex (0,2,5),true,(122511/1000000)⟩⟩, .regular ⟨.polynomial 21,[0, 88, 107, 96, 59],⟨areaIndex (0,3,5),true,(6039/50000)⟩⟩,
   .regular ⟨.polynomial 8,[88, 1, 107, 97, 5, 91, 53],⟨areaIndex (0,3,7),true,(170061/1000000)⟩⟩, .regular ⟨.polynomial 9,[103, 108, 1, 100, 117, 89, 85],⟨areaIndex (5,7,8),true,(115917/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[1, 83, 108],⟨areaIndex (3,7,9),false,(131019/250000)⟩⟩, .regular ⟨.polynomial 13,[6],⟨areaIndex (1,2,5),true,(47503/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[87, 100, 3, 11, 112, 6, 93],⟨areaIndex (4,5,7),true,(6843/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[87, 95, 112, 12, 5, 102, 75],⟨areaIndex (3,5,7),true,(24353/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[87, 92, 111, 11, 123, 9, 109],⟨areaIndex (1,2,8),true,(38947/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[68, 1, 98, 103, 121, 8],⟨areaIndex (0,2,7),true,(21769/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(21769/200000)⟩, ⟨areaIndex (1,2,8),true,(38947/200000)⟩, ⟨areaIndex (3,5,7),true,(24353/100000)⟩,
   ⟨areaIndex (4,5,7),true,(6843/50000)⟩, ⟨areaIndex (1,2,5),true,(47503/125000)⟩, ⟨areaIndex (3,7,9),false,(131019/250000)⟩,
   ⟨areaIndex (5,7,8),true,(115917/1000000)⟩, ⟨areaIndex (0,3,7),true,(170061/1000000)⟩, ⟨areaIndex (0,3,5),true,(6039/50000)⟩,
   ⟨areaIndex (0,2,5),true,(122511/1000000)⟩, ⟨areaIndex (2,4,5),true,(64541/200000)⟩, ⟨areaIndex (1,2,3),true,(47503/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[61, 6, 98, 99, 125, 124, 12],⟨areaIndex (0,1,7),true,(63697/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[6, 94, 95, 97, 8, 118],⟨areaIndex (0,3,8),true,(38333/250000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 117, 109],⟨areaIndex (0,1,8),true,(156697/500000)⟩⟩, .regular ⟨.polynomial 18,[4, 111, 106],⟨areaIndex (1,2,3),true,(76147/200000)⟩⟩,
   .regular ⟨.polynomial 19,[104, 103, 7],⟨areaIndex (2,4,5),true,(16143/50000)⟩⟩, .regular ⟨.polynomial 20,[129, 110, 13, 9, 92],⟨areaIndex (0,2,5),true,(24559/200000)⟩⟩,
   .regular ⟨.polynomial 21,[0, 103, 122, 111, 74],⟨areaIndex (0,3,5),true,(120817/1000000)⟩⟩, .regular ⟨.polynomial 8,[103, 1, 122, 112, 5, 106, 68],⟨areaIndex (0,3,7),true,(170117/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[118, 123, 1, 115, 132, 104, 100],⟨areaIndex (5,7,8),true,(115921/1000000)⟩⟩, .regular ⟨.polynomial 22,[1, 98, 123],⟨areaIndex (3,7,9),false,(26201/50000)⟩⟩,
   .regular ⟨.polynomial 13,[6],⟨areaIndex (1,2,5),true,(76147/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[102, 115, 3, 11, 127, 6, 108],⟨areaIndex (4,5,7),true,(17113/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(17113/125000)⟩, ⟨areaIndex (1,2,5),true,(76147/200000)⟩, ⟨areaIndex (3,7,9),false,(26201/50000)⟩,
   ⟨areaIndex (5,7,8),true,(115921/1000000)⟩, ⟨areaIndex (0,3,7),true,(170117/1000000)⟩, ⟨areaIndex (0,3,5),true,(120817/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(24559/200000)⟩, ⟨areaIndex (2,4,5),true,(16143/50000)⟩, ⟨areaIndex (1,2,3),true,(76147/200000)⟩,
   ⟨areaIndex (0,1,8),true,(156697/500000)⟩, ⟨areaIndex (0,3,8),true,(38333/250000)⟩, ⟨areaIndex (0,1,7),true,(63697/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[102, 110, 127, 12, 5, 117, 90],⟨areaIndex (3,5,7),true,(121797/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[102, 107, 126, 11, 138, 9, 124],⟨areaIndex (1,2,8),true,(194987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[83, 1, 113, 118, 136, 8],⟨areaIndex (0,2,7),true,(27233/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[76, 6, 113, 114, 140, 139, 12],⟨areaIndex (0,1,7),true,(127397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[6, 109, 110, 112, 8, 133],⟨areaIndex (0,3,8),true,(76679/500000)⟩⟩, .regular ⟨.polynomial 17,[1, 132, 124],⟨areaIndex (0,1,8),true,(313397/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 126, 121],⟨areaIndex (1,2,3),true,(380987/1000000)⟩⟩, .regular ⟨.polynomial 19,[119, 118, 7],⟨areaIndex (2,4,5),true,(40363/125000)⟩⟩,
   .regular ⟨.polynomial 20,[144, 125, 13, 9, 107],⟨areaIndex (0,2,5),true,(7681/62500)⟩⟩, .regular ⟨.polynomial 21,[0, 118, 137, 126, 89],⟨areaIndex (0,3,5),true,(12083/100000)⟩⟩,
   .regular ⟨.polynomial 23,[129, 1, 137, 11, 4, 121, 83],⟨areaIndex (0,1,7),true,(25503/200000)⟩⟩, .regular ⟨.polynomial 8,[119, 2, 138, 128, 6, 122, 84],⟨areaIndex (0,3,7),true,(170137/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(170137/1000000)⟩, ⟨areaIndex (0,1,7),true,(25503/200000)⟩, ⟨areaIndex (0,3,5),true,(12083/100000)⟩,
   ⟨areaIndex (0,2,5),true,(7681/62500)⟩, ⟨areaIndex (2,4,5),true,(40363/125000)⟩, ⟨areaIndex (1,2,3),true,(380987/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(313397/1000000)⟩, ⟨areaIndex (0,3,8),true,(76679/500000)⟩, ⟨areaIndex (0,1,7),true,(127397/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(27233/250000)⟩, ⟨areaIndex (1,2,8),true,(194987/1000000)⟩, ⟨areaIndex (3,5,7),true,(121797/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 24,[1, 139, 131],⟨areaIndex (0,1,8),true,(62703/200000)⟩⟩, .regular ⟨.polynomial 22,[1, 114, 139],⟨areaIndex (3,7,9),false,(131/250)⟩⟩,
   .regular ⟨.polynomial 13,[7],⟨areaIndex (1,2,5),true,(380987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[118, 131, 3, 12, 143, 7, 124],⟨areaIndex (4,5,7),true,(136917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[118, 126, 143, 13, 6, 133, 106],⟨areaIndex (3,5,7),true,(7613/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[118, 123, 142, 12, 154, 10, 140],⟨areaIndex (1,2,8),true,(48769/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[99, 1, 129, 134, 152, 9],⟨areaIndex (0,2,7),true,(108963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[5, 124, 125, 127, 7, 148],⟨areaIndex (0,3,8),true,(153367/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 140, 135],⟨areaIndex (1,2,3),true,(95269/250000)⟩⟩, .regular ⟨.polynomial 19,[133, 132, 5],⟨areaIndex (2,4,5),true,(322917/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[158, 139, 12, 7, 121],⟨areaIndex (0,2,5),true,(30733/250000)⟩⟩, .regular ⟨.polynomial 21,[0, 132, 151, 140, 103],⟨areaIndex (0,3,5),true,(60417/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(60417/500000)⟩, ⟨areaIndex (0,2,5),true,(30733/250000)⟩, ⟨areaIndex (2,4,5),true,(322917/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(95269/250000)⟩, ⟨areaIndex (0,3,8),true,(153367/1000000)⟩, ⟨areaIndex (0,2,7),true,(108963/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(48769/250000)⟩, ⟨areaIndex (3,5,7),true,(7613/31250)⟩, ⟨areaIndex (4,5,7),true,(136917/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(380987/1000000)⟩, ⟨areaIndex (3,7,9),false,(131/250)⟩, ⟨areaIndex (0,1,8),true,(62703/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 23,[143, 1, 151, 9, 11, 135, 97],⟨areaIndex (0,1,7),true,(127579/1000000)⟩⟩, .regular ⟨.polynomial 8,[133, 2, 152, 142, 5, 136, 98],⟨areaIndex (0,3,7),true,(5317/31250)⟩⟩,
   .regular ⟨.polynomial 9,[148, 153, 2, 145, 162, 134, 130],⟨areaIndex (5,7,8),true,(115923/1000000)⟩⟩, .regular ⟨.polynomial 24,[2, 154, 146],⟨areaIndex (0,1,8),true,(313579/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 129, 154],⟨areaIndex (3,7,9),false,(523993/1000000)⟩⟩, .regular ⟨.polynomial 12,[140, 139, 2],⟨areaIndex (2,5,8),true,(301923/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[9],⟨areaIndex (1,2,5),true,(95269/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[134, 147, 5, 12, 159, 9, 140],⟨areaIndex (4,5,7),true,(68461/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[134, 142, 159, 13, 8, 149, 122],⟨areaIndex (3,5,7),true,(30453/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[134, 139, 158, 13, 170, 12, 156],⟨areaIndex (1,2,8),true,(48777/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[115, 1, 145, 150, 168, 11],⟨areaIndex (0,2,7),true,(54487/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[116, 125, 5, 150, 116],⟨areaIndex (3,5,8),false,(512077/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(512077/1000000)⟩, ⟨areaIndex (0,2,7),true,(54487/500000)⟩, ⟨areaIndex (1,2,8),true,(48777/250000)⟩,
   ⟨areaIndex (3,5,7),true,(30453/125000)⟩, ⟨areaIndex (4,5,7),true,(68461/500000)⟩, ⟨areaIndex (1,2,5),true,(95269/250000)⟩,
   ⟨areaIndex (2,5,8),true,(301923/1000000)⟩, ⟨areaIndex (3,7,9),false,(523993/1000000)⟩, ⟨areaIndex (0,1,8),true,(313579/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(115923/1000000)⟩, ⟨areaIndex (0,3,7),true,(5317/31250)⟩, ⟨areaIndex (0,1,7),true,(127579/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[7, 141, 142, 144, 10, 165],⟨areaIndex (0,3,8),true,(153371/1000000)⟩⟩, .regular ⟨.polynomial 18,[3, 157, 152],⟨areaIndex (1,2,3),true,(95277/250000)⟩⟩,
   .regular ⟨.polynomial 19,[150, 149, 6],⟨areaIndex (2,4,5),true,(161461/500000)⟩⟩, .regular ⟨.polynomial 20,[175, 156, 15, 8, 138],⟨areaIndex (0,2,5),true,(1921/15625)⟩⟩,
   .regular ⟨.polynomial 21,[0, 149, 168, 157, 120],⟨areaIndex (0,3,5),true,(30209/250000)⟩⟩, .regular ⟨.polynomial 23,[160, 1, 168, 10, 13, 152, 114],⟨areaIndex (0,1,7),true,(31901/250000)⟩⟩,
   .regular ⟨.polynomial 8,[150, 2, 169, 159, 5, 153, 115],⟨areaIndex (0,3,7),true,(170147/1000000)⟩⟩, .regular ⟨.polynomial 24,[1, 170, 162],⟨areaIndex (0,1,8),true,(78401/250000)⟩⟩,
   .regular ⟨.polynomial 13,[6],⟨areaIndex (1,2,5),true,(95277/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[148, 161, 2, 10, 173, 6, 154],⟨areaIndex (4,5,7),true,(136923/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[158, 157, 0],⟨areaIndex (2,4,5),true,(322923/1000000)⟩⟩, .regular ⟨.polynomial 20,[183, 164, 6, 2, 146],⟨areaIndex (0,2,5),true,(122949/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(122949/1000000)⟩, ⟨areaIndex (2,4,5),true,(322923/1000000)⟩, ⟨areaIndex (4,5,7),true,(136923/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(95277/250000)⟩, ⟨areaIndex (0,1,8),true,(78401/250000)⟩, ⟨areaIndex (0,3,7),true,(170147/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(31901/250000)⟩, ⟨areaIndex (0,3,5),true,(30209/250000)⟩, ⟨areaIndex (0,2,5),true,(1921/15625)⟩,
   ⟨areaIndex (2,4,5),true,(161461/500000)⟩, ⟨areaIndex (1,2,3),true,(95277/250000)⟩, ⟨areaIndex (0,3,8),true,(153371/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 23,[167, 0, 175, 3, 4, 159, 121],⟨areaIndex (0,1,7),true,(63807/500000)⟩⟩, .regular ⟨.polynomial 24,[0, 176, 168],⟨areaIndex (0,1,8),true,(156807/500000)⟩⟩,
   .regular ⟨.polynomial 15,[3],⟨areaIndex (2,3,4),false,(677077/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(677077/1000000)⟩, ⟨areaIndex (0,1,8),true,(156807/500000)⟩, ⟨areaIndex (0,1,7),true,(63807/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(156807/500000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),false,(677077/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(107/200)⟩,
   ⟨areaIndex (3,5,8),false,(512077/1000000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmmmStage1
