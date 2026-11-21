module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmStage0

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,5,9),false,(76497038633/78500000000)⟩,
   ⟨areaIndex (1,3,5),false,(495078719/500000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,5),false,(878701/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(105327750317/250000000000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(76245780327/500000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (35729857/39250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (76497038633/78500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (878701/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (105327750317/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (76245780327/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 2 3 5 7 8 9

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .affine (2,7,8,9)

def clause7 : Clause := [(relation7.index facts false).getD []]

def terms8 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause8 : Clause := [(terms8.index facts).getD []]

theorem clause8_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause8).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms9 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause9 : Clause := [(terms9.index facts).getD []]

theorem clause9_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause9).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation10 : Relation := .fan (0,5,9) 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .fan (1,2,3) 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .fan (2,3,4) 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .fan (2,8,9) 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 5 0 3 8 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,2,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 0 8 1 2 3 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .fan (0,3,5) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (0,5,7) 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,5,8,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   clause8_holds S hs,
   clause9_holds S hs,
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 19, 12],⟨areaIndex (2,3,8),false,(194851/250000)⟩⟩, .regular ⟨.polynomial 1,[1, 17, 8],⟨areaIndex (2,5,7),false,(144863/200000)⟩⟩,
   .regular ⟨.polynomial 2,[26, 20, 24, 22, 3],⟨areaIndex (2,7,9),true,(93731/1000000)⟩⟩, .regular ⟨.polynomial 3,[31, 27, 30, 28, 7],⟨areaIndex (3,5,7),true,(74729/500000)⟩⟩,
   .regular ⟨.polynomial 4,[29, 12, 23, 0, 2],⟨areaIndex (3,5,8),true,(108297/1000000)⟩⟩, .regular ⟨.polynomial 5,[24, 12, 23, 13, 3],⟨areaIndex (5,8,9),true,(12631/125000)⟩⟩,
   .regular ⟨.polynomial 6,[14, 28, 12, 31, 0, 30, 5],⟨areaIndex (5,7,9),true,(105963/1000000)⟩⟩, .regular ⟨.polynomial 7,[24, 4, 13],⟨areaIndex (2,8,9),true,(279731/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[38],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 9,[24],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[14, 34, 37, 39, 1, 0],⟨areaIndex (2,5,7),false,(313263/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[1, 7, 31, 35, 41, 2],⟨areaIndex (1,2,7),true,(114429/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(114429/1000000)⟩, ⟨areaIndex (2,5,7),false,(313263/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(279731/1000000)⟩, ⟨areaIndex (5,7,9),true,(105963/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(12631/125000)⟩, ⟨areaIndex (3,5,8),true,(108297/1000000)⟩, ⟨areaIndex (3,5,7),true,(74729/500000)⟩,
   ⟨areaIndex (2,7,9),true,(93731/1000000)⟩, ⟨areaIndex (2,5,7),false,(144863/200000)⟩, ⟨areaIndex (2,3,8),false,(194851/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[2, 8, 32, 36, 34, 30],⟨areaIndex (2,7,9),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[3, 8, 32, 36, 52, 51, 50],⟨areaIndex (0,1,8),true,(991/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 22, 31, 33, 40, 29, 28],⟨areaIndex (3,4,8),true,(120609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 23, 32, 34, 40, 11],⟨areaIndex (3,5,8),true,(313/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[5, 24, 33, 35, 34, 9],⟨areaIndex (5,8,9),true,(14843/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[17, 0, 9, 36, 7, 39],⟨areaIndex (2,3,8),false,(343263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[18, 1, 10, 37, 18],⟨areaIndex (2,8,9),false,(698571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 25, 6, 36, 45, 4, 32],⟨areaIndex (3,4,7),true,(15213/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 26, 7, 37, 45, 4, 31],⟨areaIndex (3,5,7),true,(177609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[2, 27, 8, 38, 39, 4],⟨areaIndex (5,7,9),true,(109349/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[54, 53, 5],⟨areaIndex (0,5,9),true,(38093/125000)⟩⟩, .regular ⟨.polynomial 11,[11, 50, 47],⟨areaIndex (1,2,3),true,(300429/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(300429/1000000)⟩, ⟨areaIndex (0,5,9),true,(38093/125000)⟩, ⟨areaIndex (5,7,9),true,(109349/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(177609/1000000)⟩, ⟨areaIndex (3,4,7),true,(15213/125000)⟩, ⟨areaIndex (2,8,9),false,(698571/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(343263/500000)⟩, ⟨areaIndex (5,8,9),true,(14843/125000)⟩, ⟨areaIndex (3,5,8),true,(313/2500)⟩,
   ⟨areaIndex (3,4,8),true,(120609/1000000)⟩, ⟨areaIndex (0,1,8),true,(991/10000)⟩, ⟨areaIndex (2,7,9),true,(99767/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 12,[48, 45, 4],⟨areaIndex (2,3,4),true,(38463/125000)⟩⟩, .regular ⟨.polynomial 13,[42, 12, 31],⟨areaIndex (2,8,9),true,(285767/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 46, 17, 50, 16],⟨areaIndex (1,2,7),true,(121021/1000000)⟩⟩, .regular ⟨.polynomial 15,[64, 45, 4, 18, 29],⟨areaIndex (0,2,5),true,(153481/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[47, 6, 46, 36, 17],⟨areaIndex (5,8,9),true,(119247/1000000)⟩⟩, .regular ⟨.polynomial 6,[37, 51, 35, 54, 0, 53, 11],⟨areaIndex (5,7,9),true,(30691/250000)⟩⟩,
   .regular ⟨.polynomial 16,[65, 48, 39, 2, 64, 49, 20],⟨areaIndex (0,8,9),true,(96433/1000000)⟩⟩, .regular ⟨.polynomial 17,[4, 58, 55],⟨areaIndex (1,2,3),true,(307021/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[0],⟨areaIndex (1,2,5),true,(307021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[37, 57, 60, 6, 0, 23],⟨areaIndex (2,5,7),false,(622771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[24, 13, 54, 58, 2, 1],⟨areaIndex (1,2,7),true,(62961/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 43, 52, 54, 10, 50, 15],⟨areaIndex (3,4,8),true,(32337/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(32337/250000)⟩, ⟨areaIndex (1,2,7),true,(62961/500000)⟩, ⟨areaIndex (2,5,7),false,(622771/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(307021/1000000)⟩, ⟨areaIndex (1,2,3),true,(307021/1000000)⟩, ⟨areaIndex (0,8,9),true,(96433/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(30691/250000)⟩, ⟨areaIndex (5,8,9),true,(119247/1000000)⟩, ⟨areaIndex (0,2,5),true,(153481/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(121021/1000000)⟩, ⟨areaIndex (2,8,9),true,(285767/1000000)⟩, ⟨areaIndex (2,3,4),true,(38463/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 44, 53, 55, 61, 15],⟨areaIndex (3,5,8),true,(130159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[3, 45, 54, 56, 55, 7],⟨areaIndex (5,8,9),true,(121969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[38, 0, 12, 57, 28, 60],⟨areaIndex (2,3,8),false,(683313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[39, 1, 13, 58, 39],⟨areaIndex (2,8,9),false,(347673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 46, 27, 57, 15, 4, 53],⟨areaIndex (3,4,7),true,(126931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 47, 28, 58, 66, 4, 52],⟨areaIndex (3,5,7),true,(178713/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[74, 11, 4],⟨areaIndex (0,5,9),true,(155701/500000)⟩⟩, .regular ⟨.polynomial 11,[8, 70, 67],⟨areaIndex (1,2,3),true,(155961/500000)⟩⟩,
   .regular ⟨.polynomial 12,[68, 65, 3],⟨areaIndex (2,3,4),true,(312931/1000000)⟩⟩, .regular ⟨.polynomial 14,[1, 65, 12, 69, 35],⟨areaIndex (1,2,7),true,(12743/100000)⟩⟩,
   .regular ⟨.polynomial 15,[83, 64, 3, 13, 48],⟨areaIndex (0,2,5),true,(82171/500000)⟩⟩, .regular ⟨.polynomial 6,[55, 69, 53, 72, 9, 71, 8],⟨areaIndex (5,7,9),true,(1933/15625)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(1933/15625)⟩, ⟨areaIndex (0,2,5),true,(82171/500000)⟩, ⟨areaIndex (1,2,7),true,(12743/100000)⟩,
   ⟨areaIndex (2,3,4),true,(312931/1000000)⟩, ⟨areaIndex (1,2,3),true,(155961/500000)⟩, ⟨areaIndex (0,5,9),true,(155701/500000)⟩,
   ⟨areaIndex (3,5,7),true,(178713/1000000)⟩, ⟨areaIndex (3,4,7),true,(126931/1000000)⟩, ⟨areaIndex (2,8,9),false,(347673/500000)⟩,
   ⟨areaIndex (2,3,8),false,(683313/1000000)⟩, ⟨areaIndex (5,8,9),true,(121969/1000000)⟩, ⟨areaIndex (3,5,8),true,(130159/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 16,[83, 66, 57, 1, 82, 67, 38],⟨areaIndex (0,8,9),true,(48773/500000)⟩⟩, .regular ⟨.polynomial 17,[3, 76, 73],⟨areaIndex (1,2,3),true,(31343/100000)⟩⟩,
   .regular ⟨.polynomial 8,[0],⟨areaIndex (1,2,5),true,(31343/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[55, 75, 78, 5, 0, 41],⟨areaIndex (2,5,7),false,(621913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[42, 10, 72, 76, 2, 1],⟨areaIndex (1,2,7),true,(128551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 61, 70, 72, 8, 68, 12],⟨areaIndex (3,4,8),true,(65481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 62, 71, 73, 79, 12],⟨areaIndex (3,5,8),true,(16313/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[3, 63, 72, 74, 73, 7],⟨areaIndex (5,8,9),true,(122279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[56, 0, 30, 75, 46, 78],⟨areaIndex (2,3,8),false,(170751/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[57, 1, 31, 76, 57],⟨areaIndex (2,8,9),false,(173759/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 64, 45, 75, 13, 4, 71],⟨areaIndex (3,4,7),true,(127877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 65, 46, 76, 84, 4, 70],⟨areaIndex (3,5,7),true,(447/2500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(447/2500)⟩, ⟨areaIndex (3,4,7),true,(127877/1000000)⟩, ⟨areaIndex (2,8,9),false,(173759/250000)⟩,
   ⟨areaIndex (2,3,8),false,(170751/250000)⟩, ⟨areaIndex (5,8,9),true,(122279/1000000)⟩, ⟨areaIndex (3,5,8),true,(16313/125000)⟩,
   ⟨areaIndex (3,4,8),true,(65481/500000)⟩, ⟨areaIndex (1,2,7),true,(128551/1000000)⟩, ⟨areaIndex (2,5,7),false,(621913/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(31343/100000)⟩, ⟨areaIndex (1,2,3),true,(31343/100000)⟩, ⟨areaIndex (0,8,9),true,(48773/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 10,[92, 11, 4],⟨areaIndex (0,5,9),true,(12513/40000)⟩⟩, .regular ⟨.polynomial 11,[8, 88, 85],⟨areaIndex (1,2,3),true,(314551/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[86, 83, 3],⟨areaIndex (2,3,4),true,(313877/1000000)⟩⟩, .regular ⟨.polynomial 14,[1, 83, 12, 87, 53],⟨areaIndex (1,2,7),true,(2014/15625)⟩⟩,
   .regular ⟨.polynomial 15,[101, 82, 3, 13, 66],⟨areaIndex (0,2,5),true,(166847/1000000)⟩⟩, .regular ⟨.polynomial 6,[73, 87, 71, 90, 9, 89, 8],⟨areaIndex (5,7,9),true,(12381/100000)⟩⟩,
   .regular ⟨.polynomial 16,[101, 84, 75, 1, 100, 85, 56],⟨areaIndex (0,8,9),true,(97803/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 94, 91],⟨areaIndex (1,2,3),true,(19681/62500)⟩⟩,
   .regular ⟨.polynomial 8,[0],⟨areaIndex (1,2,5),true,(19681/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[73, 93, 96, 5, 0, 59],⟨areaIndex (2,5,7),false,(155429/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[60, 10, 90, 94, 2, 1],⟨areaIndex (1,2,7),true,(2018/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 79, 88, 90, 8, 86, 12],⟨areaIndex (3,4,8),true,(131257/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(131257/1000000)⟩, ⟨areaIndex (1,2,7),true,(2018/15625)⟩, ⟨areaIndex (2,5,7),false,(155429/250000)⟩,
   ⟨areaIndex (1,2,5),true,(19681/62500)⟩, ⟨areaIndex (1,2,3),true,(19681/62500)⟩, ⟨areaIndex (0,8,9),true,(97803/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(12381/100000)⟩, ⟨areaIndex (0,2,5),true,(166847/1000000)⟩, ⟨areaIndex (1,2,7),true,(2014/15625)⟩,
   ⟨areaIndex (2,3,4),true,(313877/1000000)⟩, ⟨areaIndex (1,2,3),true,(314551/1000000)⟩, ⟨areaIndex (0,5,9),true,(12513/40000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 80, 89, 91, 97, 12],⟨areaIndex (3,5,8),true,(65279/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[3, 81, 90, 92, 91, 7],⟨areaIndex (5,8,9),true,(30583/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[74, 0, 48, 93, 64, 96],⟨areaIndex (2,3,8),false,(85369/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[75, 1, 49, 94, 75],⟨areaIndex (2,8,9),false,(694983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 82, 63, 93, 13, 4, 89],⟨areaIndex (3,4,7),true,(8003/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 83, 64, 94, 102, 4, 88],⟨areaIndex (3,5,7),true,(35763/200000)⟩⟩,
   .regular ⟨.polynomial 10,[110, 11, 4],⟨areaIndex (0,5,9),true,(62627/200000)⟩⟩, .regular ⟨.polynomial 11,[8, 106, 103],⟨areaIndex (1,2,3),true,(19697/62500)⟩⟩,
   .regular ⟨.polynomial 12,[104, 101, 3],⟨areaIndex (2,3,4),true,(4907/15625)⟩⟩, .regular ⟨.polynomial 14,[1, 101, 12, 105, 71],⟨areaIndex (1,2,7),true,(129231/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[119, 100, 3, 13, 84],⟨areaIndex (0,2,5),true,(83709/500000)⟩⟩, .regular ⟨.polynomial 6,[91, 105, 89, 108, 9, 107, 8],⟨areaIndex (5,7,9),true,(61913/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(61913/500000)⟩, ⟨areaIndex (0,2,5),true,(83709/500000)⟩, ⟨areaIndex (1,2,7),true,(129231/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(4907/15625)⟩, ⟨areaIndex (1,2,3),true,(19697/62500)⟩, ⟨areaIndex (0,5,9),true,(62627/200000)⟩,
   ⟨areaIndex (3,5,7),true,(35763/200000)⟩, ⟨areaIndex (3,4,7),true,(8003/62500)⟩, ⟨areaIndex (2,8,9),false,(694983/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(85369/125000)⟩, ⟨areaIndex (5,8,9),true,(30583/250000)⟩, ⟨areaIndex (3,5,8),true,(65279/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 16,[119, 102, 93, 1, 118, 103, 74],⟨areaIndex (0,8,9),true,(48931/500000)⟩⟩, .regular ⟨.polynomial 17,[3, 112, 109],⟨areaIndex (1,2,3),true,(315231/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[0],⟨areaIndex (1,2,5),true,(315231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[91, 111, 114, 5, 0, 77],⟨areaIndex (2,5,7),false,(621671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[78, 10, 108, 112, 2, 1],⟨areaIndex (1,2,7),true,(129289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 97, 106, 108, 8, 104, 12],⟨areaIndex (3,4,8),true,(131311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 98, 107, 109, 115, 12],⟨areaIndex (3,5,8),true,(13057/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[3, 99, 108, 110, 109, 7],⟨areaIndex (5,8,9),true,(15293/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[92, 0, 66, 111, 82, 114],⟨areaIndex (2,3,8),false,(34147/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[93, 1, 67, 112, 93],⟨areaIndex (2,8,9),false,(694971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 100, 81, 111, 13, 4, 107],⟨areaIndex (3,4,7),true,(1601/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 101, 82, 112, 120, 4, 106],⟨areaIndex (3,5,7),true,(89409/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(89409/500000)⟩, ⟨areaIndex (3,4,7),true,(1601/12500)⟩, ⟨areaIndex (2,8,9),false,(694971/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(34147/50000)⟩, ⟨areaIndex (5,8,9),true,(15293/125000)⟩, ⟨areaIndex (3,5,8),true,(13057/100000)⟩,
   ⟨areaIndex (3,4,8),true,(131311/1000000)⟩, ⟨areaIndex (1,2,7),true,(129289/1000000)⟩, ⟨areaIndex (2,5,7),false,(621671/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(315231/1000000)⟩, ⟨areaIndex (1,2,3),true,(315231/1000000)⟩, ⟨areaIndex (0,8,9),true,(48931/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 10,[128, 11, 4],⟨areaIndex (0,5,9),true,(156603/500000)⟩⟩, .regular ⟨.polynomial 11,[8, 124, 121],⟨areaIndex (1,2,3),true,(315289/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[122, 119, 3],⟨areaIndex (2,3,4),true,(1963/6250)⟩⟩, .regular ⟨.polynomial 14,[1, 119, 12, 123, 89],⟨areaIndex (1,2,7),true,(129307/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[137, 118, 3, 13, 102],⟨areaIndex (0,2,5),true,(167549/1000000)⟩⟩, .regular ⟨.polynomial 6,[109, 123, 107, 126, 9, 125, 8],⟨areaIndex (5,7,9),true,(12383/100000)⟩⟩,
   .regular ⟨.polynomial 16,[137, 120, 111, 1, 136, 121, 92],⟨areaIndex (0,8,9),true,(783/8000)⟩⟩, .regular ⟨.polynomial 17,[3, 130, 127],⟨areaIndex (1,2,3),true,(315307/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[0],⟨areaIndex (1,2,5),true,(315307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[109, 129, 132, 5, 0, 95],⟨areaIndex (2,5,7),false,(621661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[96, 10, 126, 130, 2, 1],⟨areaIndex (1,2,7),true,(129321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 115, 124, 126, 8, 122, 12],⟨areaIndex (3,4,8),true,(131321/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(131321/1000000)⟩, ⟨areaIndex (1,2,7),true,(129321/1000000)⟩, ⟨areaIndex (2,5,7),false,(621661/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(315307/1000000)⟩, ⟨areaIndex (1,2,3),true,(315307/1000000)⟩, ⟨areaIndex (0,8,9),true,(783/8000)⟩,
   ⟨areaIndex (5,7,9),true,(12383/100000)⟩, ⟨areaIndex (0,2,5),true,(167549/1000000)⟩, ⟨areaIndex (1,2,7),true,(129307/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(1963/6250)⟩, ⟨areaIndex (1,2,3),true,(315289/1000000)⟩, ⟨areaIndex (0,5,9),true,(156603/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[2, 116, 125, 127, 126, 6],⟨areaIndex (5,8,9),true,(61173/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[109, 0, 83, 128, 99, 131],⟨areaIndex (2,3,8),false,(341469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[110, 1, 84, 129, 110],⟨areaIndex (2,8,9),false,(694969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 117, 98, 128, 12, 3, 124],⟨areaIndex (3,4,7),true,(25617/200000)⟩⟩,
   .regular ⟨.polynomial 10,[144, 9, 3],⟨areaIndex (0,5,9),true,(313221/1000000)⟩⟩, .regular ⟨.polynomial 11,[6, 140, 137],⟨areaIndex (1,2,3),true,(315321/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[138, 135, 2],⟨areaIndex (2,3,4),true,(62817/200000)⟩⟩, .regular ⟨.polynomial 14,[1, 135, 10, 139, 105],⟨areaIndex (1,2,7),true,(5173/40000)⟩⟩,
   .regular ⟨.polynomial 15,[153, 134, 3, 11, 118],⟨areaIndex (0,2,5),true,(83789/500000)⟩⟩, .regular ⟨.polynomial 18,[3, 149, 142, 103, 12, 152, 120],⟨areaIndex (0,2,8),true,(12869/100000)⟩⟩,
   .regular ⟨.polynomial 6,[126, 140, 124, 143, 9, 142, 8],⟨areaIndex (5,7,9),true,(123831/1000000)⟩⟩, .regular ⟨.polynomial 16,[154, 137, 128, 2, 153, 138, 109],⟨areaIndex (0,8,9),true,(48939/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(48939/500000)⟩, ⟨areaIndex (5,7,9),true,(123831/1000000)⟩, ⟨areaIndex (0,2,8),true,(12869/100000)⟩,
   ⟨areaIndex (0,2,5),true,(83789/500000)⟩, ⟨areaIndex (1,2,7),true,(5173/40000)⟩, ⟨areaIndex (2,3,4),true,(62817/200000)⟩,
   ⟨areaIndex (1,2,3),true,(315321/1000000)⟩, ⟨areaIndex (0,5,9),true,(313221/1000000)⟩, ⟨areaIndex (3,4,7),true,(25617/200000)⟩,
   ⟨areaIndex (2,8,9),false,(694969/1000000)⟩, ⟨areaIndex (2,3,8),false,(341469/500000)⟩, ⟨areaIndex (5,8,9),true,(61173/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 17,[4, 147, 144],⟨areaIndex (1,2,3),true,(12613/40000)⟩⟩, .regular ⟨.polynomial 8,[0],⟨areaIndex (1,2,5),true,(12613/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[126, 146, 149, 6, 108, 4, 157],⟨areaIndex (0,7,8),true,(493/5000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[127, 147, 150, 7, 1, 113],⟨areaIndex (2,5,7),false,(621659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[114, 28, 144, 148, 3, 2],⟨areaIndex (1,2,7),true,(8083/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 133, 142, 144, 10, 140, 13],⟨areaIndex (3,4,8),true,(65661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 134, 143, 145, 151, 30],⟨areaIndex (3,5,8),true,(130573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[3, 135, 144, 146, 145, 8],⟨areaIndex (5,8,9),true,(122347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[128, 0, 102, 147, 128],⟨areaIndex (2,8,9),false,(86871/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 135, 116, 146, 14, 3, 142],⟨areaIndex (3,4,7),true,(64043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 136, 117, 147, 155, 3, 141],⟨areaIndex (3,5,7),true,(178819/1000000)⟩⟩, .regular ⟨.polynomial 19,[166, 163, 4],⟨areaIndex (0,3,5),true,(316573/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(316573/1000000)⟩, ⟨areaIndex (3,5,7),true,(178819/1000000)⟩, ⟨areaIndex (3,4,7),true,(64043/500000)⟩,
   ⟨areaIndex (2,8,9),false,(86871/125000)⟩, ⟨areaIndex (5,8,9),true,(122347/1000000)⟩, ⟨areaIndex (3,5,8),true,(130573/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(65661/500000)⟩, ⟨areaIndex (1,2,7),true,(8083/62500)⟩, ⟨areaIndex (2,5,7),false,(621659/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(493/5000)⟩, ⟨areaIndex (1,2,5),true,(12613/40000)⟩, ⟨areaIndex (1,2,3),true,(12613/40000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 20,[164, 9, 140],⟨areaIndex (0,5,7),true,(1423/5000)⟩⟩, .regular ⟨.polynomial 10,[165, 13, 5],⟨areaIndex (0,5,9),true,(12529/40000)⟩⟩,
   .regular ⟨.polynomial 11,[9, 161, 158],⟨areaIndex (1,2,3),true,(4927/15625)⟩⟩, .regular ⟨.polynomial 12,[159, 156, 5],⟨areaIndex (2,3,4),true,(157043/500000)⟩⟩,
   .regular ⟨.polynomial 14,[1, 156, 14, 160, 126],⟨areaIndex (1,2,7),true,(129329/1000000)⟩⟩, .regular ⟨.polynomial 15,[174, 155, 3, 15, 139],⟨areaIndex (0,2,5),true,(33517/200000)⟩⟩,
   .regular ⟨.polynomial 16,[173, 156, 147, 0, 172, 157, 128],⟨areaIndex (0,8,9),true,(97879/1000000)⟩⟩, .regular ⟨.polynomial 21,[171, 0, 11],⟨areaIndex (0,5,9),true,(156613/500000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 167, 164],⟨areaIndex (1,2,3),true,(315329/1000000)⟩⟩, .regular ⟨.polynomial 8,[0],⟨areaIndex (1,2,5),true,(315329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[147, 15, 174, 177, 181, 1, 0],⟨areaIndex (1,2,8),true,(140061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[147, 167, 170, 6, 1, 133],⟨areaIndex (2,5,7),false,(310829/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(310829/500000)⟩, ⟨areaIndex (1,2,8),true,(140061/1000000)⟩, ⟨areaIndex (1,2,5),true,(315329/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(315329/1000000)⟩, ⟨areaIndex (0,5,9),true,(156613/500000)⟩, ⟨areaIndex (0,8,9),true,(97879/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(33517/200000)⟩, ⟨areaIndex (1,2,7),true,(129329/1000000)⟩, ⟨areaIndex (2,3,4),true,(157043/500000)⟩,
   ⟨areaIndex (1,2,3),true,(4927/15625)⟩, ⟨areaIndex (0,5,9),true,(12529/40000)⟩, ⟨areaIndex (0,5,7),true,(1423/5000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[134, 13, 164, 168, 3, 2],⟨areaIndex (1,2,7),true,(12933/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 153, 162, 164, 9, 160, 15],⟨areaIndex (3,4,8),true,(131323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[17, 152, 133, 163, 10, 0, 159],⟨areaIndex (3,4,7),true,(128087/1000000)⟩⟩, .regular ⟨.polynomial 11,[2, 174, 171],⟨areaIndex (1,2,3),true,(31533/100000)⟩⟩,
   .regular ⟨.polynomial 12,[172, 169, 1],⟨areaIndex (2,3,4),true,(314087/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(314087/1000000)⟩, ⟨areaIndex (1,2,3),true,(31533/100000)⟩, ⟨areaIndex (3,4,7),true,(128087/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(131323/1000000)⟩, ⟨areaIndex (1,2,7),true,(12933/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(316573/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(878701/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(1423/5000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(156613/500000)⟩, ⟨areaIndex (0,7,8),true,(493/5000)⟩, ⟨areaIndex (1,2,3),true,(31533/100000)⟩,
   ⟨areaIndex (1,2,7),true,(12933/100000)⟩, ⟨areaIndex (1,2,8),true,(140061/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(314087/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(123831/1000000)⟩, ⟨areaIndex (5,8,9),true,(122347/1000000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmStage0
